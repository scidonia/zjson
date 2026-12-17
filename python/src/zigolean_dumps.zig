// zigolean_dumps.zig -- strict JSON text production.
//
// The encoder writes the text of one JSON value and owns its output buffer;
// it knows nothing about CPython.  The adapter in `zigolean_json_ext.zig`
// walks Python objects and calls these entry points, and the caller frees the
// buffer with `Encoder.deinit`.
//
// A document that fits `Buffer.inline_cap` never allocates: the bytes live on
// the caller's stack and the only copy is the one into the returned `bytes`.
// A larger document grows onto the heap by allocating a new span, copying the
// bytes already written, and freeing the old span.  It never uses `realloc` or
// a general allocator: the extension's dynamic surface is audited, and
// `malloc`/`free` are the only allocation symbols it may name.

const std = @import("std");

extern fn malloc(n: usize) ?*anyopaque;
extern fn free(p: ?*anyopaque) void;

/// The decoder's own nesting limit (`zigolean_sink.zig`): a 1025th open
/// container is refused, so an encoded document round-trips through `loads`.
pub const max_depth: usize = 1024;

pub const EncodeError = error{
    NoMemory,
    UnsupportedType,
    NonStringKey,
    NonStringKeyType,
    IntKeyRange,
    StrictInteger,
    CircularReference,
    DepthExceeded,
    NonFiniteFloat,
    UnbalancedContainer,
    DefaultRecursionLimit,
    TimeTzinfoSet,
};

/// The option bits the encoder acts on.  The values are orjson's public
/// `OPT_*` values, so a caller can pass the same integer to either library.
pub const opt_indent_2: u64 = 1;
pub const opt_non_str_keys: u64 = 4;
pub const opt_sort_keys: u64 = 32;
pub const opt_strict_integer: u64 = 64;
pub const opt_append_newline: u64 = 1024;

/// The flags a `dumps` call sets, decoded once at the adapter boundary.
pub const Options = struct {
    indent_2: bool = false,
    non_str_keys: bool = false,
    sort_keys: bool = false,
    strict_integer: bool = false,
    append_newline: bool = false,

    pub fn fromBits(bits: u64) Options {
        return .{
            .indent_2 = bits & opt_indent_2 != 0,
            .non_str_keys = bits & opt_non_str_keys != 0,
            .sort_keys = bits & opt_sort_keys != 0,
            .strict_integer = bits & opt_strict_integer != 0,
            .append_newline = bits & opt_append_newline != 0,
        };
    }
};

// ---------------------------------------------------------------------------
// Output buffer.
// ---------------------------------------------------------------------------

/// Storage that outgrows the inline span under a caller's control.  The
/// adapter uses it to encode straight into the `bytes` object it returns:
/// the first grow creates that object, a later grow resizes it in place, and
/// `release` drops it on any path that does not hand it back.  A grow must
/// preserve the first `len` bytes it is given (a resize does; the first call
/// has none).
pub const Owner = struct {
    ctx: *anyopaque,
    grow: *const fn (ctx: *anyopaque, old: ?[*]u8, len: usize, new_cap: usize) ?[*]u8,
    release: *const fn (ctx: *anyopaque) void,
};

pub const Buffer = struct {
    const inline_cap = 512;

    /// The shortest decimal that round-trips need not be the shortest *text*
    /// for the floats an interpreter hands out most often: a value that is an
    /// integer divided by a power of ten.  `writeShortFloat` finds such a form
    /// and writes it; a value with no such form within ten decimal places is
    /// left to the general renderer.
    pub fn appendShortFloat(self: *Buffer, value: f64) EncodeError!bool {
        try self.ensure(max_short_float);
        const len = writeShortFloat(self.base() + self.len, value) orelse return false;
        self.len += len;
        return true;
    }

    storage: [inline_cap]u8 = undefined,
    heap: ?[*]u8 = null,
    owner: ?Owner = null,
    len: usize = 0,
    cap: usize = inline_cap,

    /// Route heap growth through `owner`.  The buffer starts with no owner;
    /// the adapter installs one before the walk so the whole document is
    /// written where the returned object will hold it.
    pub fn setOwner(self: *Buffer, owner: Owner) void {
        self.owner = owner;
    }

    /// Reserve room for `extra` more bytes.  A container calls this with its
    /// member count so the buffer reaches its working size in one step.
    pub inline fn reserve(self: *Buffer, extra: usize) EncodeError!void {
        try self.ensure(extra);
    }

    inline fn base(self: *Buffer) [*]u8 {
        return self.heap orelse @as([*]u8, @ptrCast(&self.storage));
    }

    inline fn baseConst(self: *const Buffer) [*]const u8 {
        return self.heap orelse @as([*]const u8, @ptrCast(&self.storage));
    }

    pub fn bytes(self: *const Buffer) []const u8 {
        if (self.len == 0) return "";
        return self.baseConst()[0..self.len];
    }

    /// Leave at least `extra` more bytes writable, growing the capacity until
    /// the request fits.  Overflow is an allocation failure.  Under an owner
    /// the capacity doubles from a page and the owner's resize preserves the
    /// bytes already written; otherwise a fresh span is allocated and the
    /// bytes are copied.
    inline fn ensure(self: *Buffer, extra: usize) EncodeError!void {
        const need = std.math.add(usize, self.len, extra) catch return error.NoMemory;
        if (need <= self.cap) return;
        if (self.owner) |owner| {
            var new_cap: usize = @max(self.cap, 8192);
            while (new_cap < need) new_cap = std.math.mul(usize, new_cap, 4) catch return error.NoMemory;
            const raw = owner.grow(owner.ctx, self.heap, self.len, new_cap) orelse
                return error.NoMemory;
            const new: [*]u8 = @ptrCast(raw);
            if (self.heap == null) copyBytes(new, self.baseConst()[0..self.len]);
            self.heap = new;
            self.cap = new_cap;
            return;
        }
        // A document that outgrows the inline span starts at a page and then
        // quadruples: the copies before the final span are a fraction of the
        // text, where doubling would copy it twice over.
        var new_cap: usize = @max(self.cap, 8192);
        while (new_cap < need) new_cap = std.math.mul(usize, new_cap, 4) catch return error.NoMemory;
        const raw = malloc(new_cap) orelse return error.NoMemory;
        const new: [*]u8 = @ptrCast(raw);
        copyBytes(new, self.baseConst()[0..self.len]);
        if (self.heap) |old| free(old);
        self.heap = new;
        self.cap = new_cap;
    }

    pub inline fn appendByte(self: *Buffer, b: u8) EncodeError!void {
        if (self.len >= self.cap) try self.ensure(1);
        self.base()[self.len] = b;
        self.len += 1;
    }

    pub inline fn appendSlice(self: *Buffer, s: []const u8) EncodeError!void {
        if (s.len == 0) return;
        if (s.len > self.cap - self.len) try self.ensure(s.len);
        copyBytes(self.base() + self.len, s);
        self.len += s.len;
    }

    /// Append the decimal spelling of one `u64` magnitude, with an optional
    /// minus sign.  The digits are written forward from a count computed up
    /// front, so no temporary buffer is copied.
    pub inline fn appendInt(self: *Buffer, negative: bool, magnitude: u64) EncodeError!void {
        if (magnitude <= max_u32) {
            // A `u32` magnitude — every one-digit `PyLong` — takes the short
            // writer, and its ten-digit worst case is reserved in one check.
            try self.ensure(12);
            self.len += writeDigits32(self.base() + self.len, negative, @intCast(magnitude));
            return;
        }
        const total = digitCount(negative, magnitude);
        try self.ensure(total);
        self.len += writeDigits(self.base() + self.len, negative, magnitude);
    }

    /// Re-initialise in place after the owner has released its storage.
    /// Assigning a `Buffer` literal would copy the whole inline span, so
    /// callers that keep the buffer on the stack reset the live fields.
    pub fn reset(self: *Buffer) void {
        self.heap = null;
        self.owner = null;
        self.len = 0;
        self.cap = inline_cap;
    }

    /// Release whatever outlived the walk.  With an owner the owner decides;
    /// otherwise the buffer frees its own heap span.
    pub fn deinit(self: *Buffer) void {
        if (self.owner) |owner| {
            owner.release(owner.ctx);
        } else if (self.heap) |p| {
            free(p);
        }
        self.heap = null;
        self.owner = null;
        self.len = 0;
        self.cap = inline_cap;
    }
};

/// The most bytes `writeShortFloat` can produce: sign, sixteen mantissa
/// digits, `e-`, and one exponent digit.  The cursor reserves this much for
/// either float form before choosing one.
const max_short_float = 32;

/// Room reserved before a scalar item: comma, sign, twenty digits, and the
/// float form's margin.
pub const scalar_room = 64;

/// The longest body written under a worst-case escape reservation.  A longer
/// body reserves only its own length, so one huge string cannot turn into a
/// sixfold buffer.
const string_reserve_limit = 512;

/// Room for the text of one non-`str` object key: a signed 64-bit integer
/// needs twenty bytes, a float's scientific spelling at most twenty-four,
/// and the canonical `uuid.UUID` text is thirty-six.
pub const key_text_cap = 40;

/// `2^53 - 1`, the largest integer `OPT_STRICT_INTEGER` admits.
pub const max_strict_integer: u64 = 9007199254740991;

/// Total bytes of the decimal spelling of one `u64` magnitude, sign included.
inline fn digitCount(negative: bool, magnitude: u64) usize {
    return decimalDigitCount(magnitude) + @intFromBool(negative);
}

/// Write `magnitude` as decimal text, with an optional minus sign, into
/// `out`, and return the bytes written.  A non-`str` object key uses this.
pub fn writeIntText(out: *[key_text_cap]u8, negative: bool, magnitude: u64) []const u8 {
    return out[0..writeDigits(out, negative, magnitude)];
}

/// Whether a decimal spelling is within `OPT_STRICT_INTEGER`'s bound.
pub fn decimalWithin53(text: []const u8) bool {
    const body = if (text.len > 0 and text[0] == '-') text[1..] else text;
    const limit = "9007199254740991";
    if (body.len != limit.len) return body.len < limit.len;
    return std.mem.order(u8, body, limit) != .gt;
}

/// Whether a decimal spelling is within the 64-bit range that
/// `OPT_NON_STR_KEYS` admits for an integer key: `[-2^63, 2^64 - 1]`, the
/// same asymmetric range orjson accepts.
pub fn decimalWithin64(text: []const u8, negative: bool) bool {
    const body = if (text.len > 0 and text[0] == '-') text[1..] else text;
    const limit = if (negative) "9223372036854775808" else "18446744073709551615";
    if (body.len != limit.len) return body.len < limit.len;
    return std.mem.order(u8, body, limit) != .gt;
}

/// The key text of a float under `OPT_NON_STR_KEYS`.  orjson writes the
/// shortest round-trip digits positionally while the decimal exponent is in
/// `[-5, 16)` and scientifically outside it, with an explicit sign on a
/// positive exponent and a trailing `.0` on an integer-valued positional
/// form.  A non-finite value is the key `null`, which is what orjson writes.
pub fn keyFloatText(out: *[key_text_cap]u8, value: f64) EncodeError![]const u8 {
    if (!std.math.isFinite(value)) return "null";
    var sci_buf: [64]u8 = undefined;
    const sci = std.fmt.float.render(&sci_buf, value, .{ .mode = .scientific }) catch
        return error.NoMemory;
    var w: usize = 0;
    var i: usize = 0;
    if (sci[0] == '-') {
        out[w] = '-';
        w += 1;
        i = 1;
    }
    var e_pos = i;
    while (sci[e_pos] != 'e') : (e_pos += 1) {}
    const exp = std.fmt.parseInt(i32, sci[e_pos + 1 ..], 10) catch return error.NoMemory;

    var digits: [24]u8 = undefined;
    var nd: usize = 0;
    for (sci[i..e_pos]) |ch| {
        if (ch == '.') continue;
        digits[nd] = ch;
        nd += 1;
    }

    if (exp >= -5 and exp < 16) {
        if (exp < 0) {
            out[w] = '0';
            out[w + 1] = '.';
            w += 2;
            var zeros: i32 = -exp - 1;
            while (zeros > 0) : (zeros -= 1) {
                out[w] = '0';
                w += 1;
            }
            @memcpy(out[w..][0..nd], digits[0..nd]);
            w += nd;
        } else {
            const int_len: usize = @intCast(exp + 1);
            if (nd <= int_len) {
                @memcpy(out[w..][0..nd], digits[0..nd]);
                w += nd;
                var zeros = int_len - nd;
                while (zeros > 0) : (zeros -= 1) {
                    out[w] = '0';
                    w += 1;
                }
                out[w] = '.';
                out[w + 1] = '0';
                w += 2;
            } else {
                @memcpy(out[w..][0..int_len], digits[0..int_len]);
                w += int_len;
                out[w] = '.';
                w += 1;
                const rest = nd - int_len;
                @memcpy(out[w..][0..rest], digits[int_len..nd]);
                w += rest;
            }
        }
    } else {
        out[w] = digits[0];
        w += 1;
        if (nd > 1) {
            out[w] = '.';
            w += 1;
            @memcpy(out[w..][0..nd - 1], digits[1..nd]);
            w += nd - 1;
        }
        out[w] = 'e';
        w += 1;
        if (exp < 0) {
            out[w] = '-';
        } else {
            out[w] = '+';
        }
        w += 1;
        const magnitude: u32 = if (exp < 0) @intCast(-@as(i64, exp)) else @intCast(exp);
        var num_buf: [8]u8 = undefined;
        const num = std.fmt.bufPrint(&num_buf, "{d}", .{magnitude}) catch return error.NoMemory;
        @memcpy(out[w..][0..num.len], num);
        w += num.len;
    }
    return out[0..w];
}

/// Write the decimal spelling of a `u32` magnitude, with an optional minus
/// sign, starting at `p`, and return the byte count.  The magnitude is split
/// into four-digit groups, so the arithmetic stays 32-bit and the leading
/// group carries the only variable width.
inline fn writeDigits32(p_in: [*]u8, negative: bool, magnitude: u32) usize {
    var p = p_in;
    if (negative) {
        p[0] = '-';
        p += 1;
    }
    var len: usize = 0;
    if (magnitude < 10_000) {
        len = write4(p, magnitude);
    } else if (magnitude < 100_000_000) {
        len = write4(p, magnitude / 10_000);
        write4Pad(p + len, magnitude % 10_000);
        len += 4;
    } else {
        const high = magnitude / 100_000_000;
        if (high >= 10) {
            writePair(p, high);
            len = 2;
        } else {
            p[0] = '0' + @as(u8, @intCast(high));
            len = 1;
        }
        const low = magnitude % 100_000_000;
        write4Pad(p + len, low / 10_000);
        write4Pad(p + len + 4, low % 10_000);
        len += 8;
    }
    return @intFromPtr(p) - @intFromPtr(p_in) + len;
}

/// Write the decimal spelling of `magnitude`, with an optional minus sign,
/// starting at `p`, and return the byte count.  The digit count is known up
/// front, so the digits are written in place with no temporary buffer.
///
/// The magnitudes that dominate a document are split into their two-digit
/// groups with the quotient that places each group; those quotients are
/// independent, so the small path carries no serial division chain.  Nine or
/// more digits -- rare enough to keep off the small path -- keep the loop.
/// Every group is copied from the two-byte decimal table.
inline fn writeDigits(p_in: [*]u8, negative: bool, magnitude: u64) usize {
    var p = p_in;
    if (negative) {
        p[0] = '-';
        p += 1;
    }
    const n = decimalDigitCount(magnitude);
    if (magnitude < 100) {
        if (n == 1) {
            p[0] = '0' + @as(u8, @intCast(magnitude));
        } else {
            writePair(p, @intCast(magnitude));
        }
    } else if (magnitude < 10000) {
        const q1 = magnitude / 100;
        if (n == 3) {
            p[0] = '0' + @as(u8, @intCast(q1));
            writePair(p + 1, @intCast(magnitude - q1 * 100));
        } else {
            writePair(p, @intCast(q1));
            writePair(p + 2, @intCast(magnitude - q1 * 100));
        }
    } else if (magnitude < 1000000) {
        const q1 = magnitude / 100;
        const q2 = magnitude / 10000;
        writePair(p + n - 2, @intCast(magnitude - q1 * 100));
        writePair(p + n - 4, @intCast(q1 - q2 * 100));
        if (n == 6) {
            writePair(p, @intCast(q2));
        } else {
            p[0] = '0' + @as(u8, @intCast(q2));
        }
    } else if (magnitude < 100000000) {
        const q1 = magnitude / 100;
        const q2 = magnitude / 10000;
        const q3 = magnitude / 1000000;
        writePair(p + n - 2, @intCast(magnitude - q1 * 100));
        writePair(p + n - 4, @intCast(q1 - q2 * 100));
        writePair(p + n - 6, @intCast(q2 - q3 * 100));
        if (n == 8) {
            writePair(p, @intCast(q3));
        } else {
            p[0] = '0' + @as(u8, @intCast(q3));
        }
    } else {
        var x = magnitude;
        var i = n;
        while (i >= 2) {
            const q = x / 100;
            writePair(p + i - 2, @intCast(x - q * 100));
            x = q;
            i -= 2;
        }
        if (i == 1) p[0] = '0' + @as(u8, @intCast(x));
    }
    return n + @intFromBool(negative);
}

/// The largest magnitude the 32-bit writer takes.
const max_u32: u64 = 0xFFFF_FFFF;

/// `10^k` is an exact `f64` for every `k` here.
const pow10_f64 = [16]f64{
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,
    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
};

/// Round a non-negative value to an integer.  The SSE2 add/subtract form is
/// exact below 2^52 except that it breaks a tie to even, so a tie is nudged
/// up to the half-away result the search's spelling is defined with.  Larger
/// magnitudes are integers already and keep the library's rounder.
inline fn roundToInteger(value: f64) f64 {
    const shift = 4503599627370496.0; // 2^52
    if (value < shift) {
        var rounded = (value + shift) - shift;
        if (value - rounded == 0.5) rounded += 1.0;
        return rounded;
    }
    return @round(value);
}

/// Write `value` as the shortest round-tripping mantissa/exponent form when
/// it is an integer divided by a power of ten: `m / 10^k` is checked against
/// `value` itself, and the accepted form is `me-k`.  The division is the
/// round-trip check, so the text always parses back to the same `f64`.
/// Returns null when no form within ten decimal places applies.
fn writeShortFloat(p: [*]u8, value: f64) ?usize {
    const negative = std.math.signbit(value);
    const abs = @abs(value);
    if (abs == 0) {
        if (negative) {
            p[0] = '-';
            p[1] = '0';
            p[2] = 'e';
            p[3] = '0';
            return 4;
        }
        p[0] = '0';
        p[1] = 'e';
        p[2] = '0';
        return 3;
    }
    // Below 1e-9 or at/above 1e15 a ten-place mantissa is not an exact
    // `f64`, so the search cannot succeed.
    if (abs < 1e-9 or abs >= 1e15) return null;
    // Only an integer value can be `m / 10^0`; testing that form first lets
    // every fractional value start the search at one decimal place.
    if (roundToInteger(abs) == abs) {
        var q = p + writeDigits(p, negative, @intFromFloat(abs));
        q[0] = 'e';
        q[1] = '0';
        return @intFromPtr(q) + 2 - @intFromPtr(p);
    }
    var k: usize = 1;
    while (k <= 9) : (k += 1) {
        const scaled = abs * pow10_f64[k];
        const rounded = roundToInteger(scaled);
        if (rounded >= 1.0 and rounded <= 9007199254740992.0) {
            const m: u64 = @intFromFloat(rounded);
            if (@as(f64, @floatFromInt(m)) / pow10_f64[k] == abs) {
                var q = p + writeDigits(p, negative, m);
                q[0] = 'e';
                q += 1;
                if (k == 0) {
                    q[0] = '0';
                    q += 1;
                } else {
                    q[0] = '-';
                    q += 1;
                    q += writeDigits(q, false, k);
                }
                return @intFromPtr(q) - @intFromPtr(p);
            }
        }
    }
    return null;
}

/// A write head into a `Buffer`.  The bytes between `p` and `end` are free:
/// a container writes its whole run of items through one cursor, so the
/// buffer's `len` is not reloaded and stored for every separator and digit.
/// `sync` hands the bytes written back to the buffer, and `refill` re-acquires
/// the head after a `sync` and any growth.
pub const Cursor = struct {
    buf: *Buffer,
    p: [*]u8,
    end: [*]u8,

    pub inline fn init(buf: *Buffer) Cursor {
        return .{ .buf = buf, .p = buf.base() + buf.len, .end = buf.base() + buf.cap };
    }

    pub inline fn room(self: *const Cursor) usize {
        return @intFromPtr(self.end) - @intFromPtr(self.p);
    }

    /// Record the bytes written so far as the buffer's length.
    pub inline fn sync(self: *Cursor) void {
        self.buf.len = @intFromPtr(self.p) - @intFromPtr(self.buf.baseConst());
    }

    /// Re-acquire the head from the buffer after a call that wrote through the
    /// buffer directly, which may have moved the storage.  The stale pointer
    /// is never read.
    pub inline fn reacquire(self: *Cursor) void {
        self.p = self.buf.base() + self.buf.len;
        self.end = self.buf.base() + self.buf.cap;
    }

    /// Leave at least `want` bytes free, growing the buffer if it must.
    pub fn refill(self: *Cursor, want: usize) EncodeError!void {
        self.sync();
        if (self.buf.cap - self.buf.len < want) try self.buf.ensure(want);
        self.p = self.buf.base() + self.buf.len;
        self.end = self.buf.base() + self.buf.cap;
    }

    pub inline fn putByte(self: *Cursor, b: u8) EncodeError!void {
        if (self.p == self.end) try self.refill(16);
        self.p[0] = b;
        self.p += 1;
    }

    /// Start a pretty-printed item: a newline and `width` spaces.
    pub inline fn putNewlineIndent(self: *Cursor, width: usize) EncodeError!void {
        const need = width + 64;
        if (self.room() < need) try self.refill(need);
        self.p[0] = '\n';
        if (width != 0) writeSpaces(self.p + 1, width);
        self.p += width + 1;
    }

    /// Append `s` whole.  A caller that writes one scalar after another
    /// reserves room once and uses `putUnchecked`.
    pub fn appendBytes(self: *Cursor, s: []const u8) EncodeError!void {
        if (s.len == 0) return;
        if (s.len > self.room()) try self.refill(s.len);
        copyBytes(self.p, s);
        self.p += s.len;
    }

    /// Append `s`, which the caller has already made room for.
    pub inline fn putUnchecked(self: *Cursor, s: []const u8) void {
        copyBytes(self.p, s);
        self.p += s.len;
    }

    /// The scalar writers below assume the caller reserved room for a whole
    /// scalar (at least `scalar_room` bytes); they write without a capacity
    /// test.  `putFloatUnchecked` falls back to the checked path when the
    /// value needs the general renderer.
    pub inline fn putIntUnchecked(self: *Cursor, negative: bool, magnitude: u64) void {
        if (magnitude <= max_u32) {
            self.p += writeDigits32(self.p, negative, @intCast(magnitude));
        } else {
            self.p += writeDigits(self.p, negative, magnitude);
        }
    }

    pub inline fn putBoolUnchecked(self: *Cursor, value: bool) void {
        // Both spellings fit one word; the trailing zero bytes are never part
        // of the output.
        const pattern: u64 = if (value) 0x00000000_65757274 else 0x00000065_736c6166;
        storeWord(self.p, pattern);
        self.p += if (value) 4 else 5;
    }

    pub inline fn putNullUnchecked(self: *Cursor) void {
        storeWord32(self.p, 0x6c6c756e);
        self.p += 4;
    }

    pub fn putFloatUnchecked(self: *Cursor, value: f64) EncodeError!void {
        if (!std.math.isFinite(value)) return error.NonFiniteFloat;
        if (writeShortFloat(self.p, value)) |len| {
            self.p += len;
            return;
        }
        try self.putFloat(value);
    }

    /// Float text for a scalar whose room was reserved by the caller.
    pub fn putFloat(self: *Cursor, value: f64) EncodeError!void {
        if (!std.math.isFinite(value)) return error.NonFiniteFloat;
        if (self.room() < max_short_float) try self.refill(max_short_float);
        if (writeShortFloat(self.p, value)) |len| {
            self.p += len;
            return;
        }
        var tmp: [64]u8 = undefined;
        const text = std.fmt.float.render(&tmp, value, .{ .mode = .scientific }) catch
            return error.NoMemory;
        try self.appendBytes(text);
    }

    /// A quoted string.  A body at most `string_reserve_limit` bytes is
    /// written under one worst-case reservation, block by block with a table
    /// escape for each byte that needs one.  A longer body reserves only its
    /// own length and uses the checked writer, so one huge string does not
    /// turn into a sixfold buffer.
    pub inline fn putString(self: *Cursor, value: []const u8) EncodeError!void {
        if (value.len <= string_reserve_limit) return self.putReservedQuoted(value, false, true);
        return self.putCheckedQuoted(value, false);
    }

    /// A string written by a container loop that has already reserved
    /// `scalar_room` bytes at this write head.  A body that fits that span is
    /// quoted without another capacity test; anything longer takes the
    /// checked writer.
    pub inline fn putStringReserved(self: *Cursor, value: []const u8) EncodeError!void {
        if (value.len <= scalar_room - 3) return self.putReservedQuoted(value, false, false);
        return self.putString(value);
    }

    /// An object key: the quoted string and its separating colon.
    pub inline fn putKey(self: *Cursor, value: []const u8) EncodeError!void {
        if (value.len <= string_reserve_limit) return self.putReservedQuoted(value, true, true);
        return self.putCheckedQuoted(value, true);
    }

    /// A key written after its container loop reserved `scalar_room` bytes
    /// and wrote the separator.  A body whose quote, colon and escapes fit
    /// that span skips the capacity test.
    pub inline fn putKeyReserved(self: *Cursor, value: []const u8) EncodeError!void {
        if (value.len <= scalar_room - 4) return self.putReservedQuoted(value, true, false);
        return self.putKey(value);
    }

    /// Write a quoted body at most `string_reserve_limit` bytes long.  The
    /// scan copies clean sixteen-byte blocks -- with an overlapping last
    /// block, so a body that ends mid-block still has no per-byte tail -- and
    /// only a body that really needs an escape reserves the wide form and
    /// re-enters the escaping writer from the block that holds the first one.
    inline fn putReservedQuoted(
        self: *Cursor,
        value: []const u8,
        key: bool,
        comptime checked: bool,
    ) EncodeError!void {
        const suffix = 2 + @as(usize, @intFromBool(key));
        if (comptime checked) {
            const need = std.math.add(usize, value.len, suffix) catch return error.NoMemory;
            if (need > self.room()) try self.refill(need);
        }
        const start = self.p;
        start[0] = '"';
        const copied = copyCleanPrefix(start + 1, value);
        if (copied == value.len) {
            start[value.len + 1] = '"';
            if (key) start[value.len + 2] = ':';
            self.p = start + value.len + suffix;
            return;
        }
        self.p = start + 1 + copied;
        // From the first escaped block on, every byte may grow to six.  Only
        // this tail is reserved wide, never the whole body.
        const remaining = value.len - copied;
        const extra = 6 * remaining + 16;
        if (extra > self.room()) try self.refill(extra);
        try self.escapeBodyReserved(value, copied);
        try self.putByte('"');
        if (key) try self.putByte(':');
    }

    /// A body too long for a worst-case reservation: quote, copy the clean
    /// prefix in one pass, then escape the rest with capacity checks.
    inline fn putCheckedQuoted(self: *Cursor, value: []const u8, key: bool) EncodeError!void {
        const need = std.math.add(usize, value.len, 2 + @as(usize, @intFromBool(key))) catch return error.NoMemory;
        if (need > self.room()) try self.refill(need);
        const start = self.p;
        start[0] = '"';
        const copied = copyCleanPrefix(start + 1, value);
        if (copied == value.len) {
            start[value.len + 1] = '"';
            if (key) start[value.len + 2] = ':';
            self.p = start + need;
            return;
        }
        self.p = start + 1 + copied;
        try self.escapeBodyFrom(value, copied);
        try self.putByte('"');
        if (key) try self.putByte(':');
    }

    /// The escaping writer under the wide reservation `putReservedQuoted`
    /// made: every store below is inside the reserved span, so there is no
    /// capacity test.
    inline fn escapeBodyReserved(self: *Cursor, value: []const u8, from: usize) EncodeError!void {
        var src: usize = from;
        var dst = self.p;
        while (src + 16 <= value.len) {
            const block: @Vector(16, u8) = value[src..][0..16].*;
            @as(*align(1) @Vector(16, u8), @ptrCast(dst)).* = block;
            const mask = specialMask(block);
            if (mask == 0) {
                src += 16;
                dst += 16;
                continue;
            }
            const clean = @ctz(mask);
            src += clean;
            dst += clean;
            dst += writeEscape(dst, value[src]);
            src += 1;
        }
        while (src < value.len) : (src += 1) {
            const b = value[src];
            if (needsEscape(b)) {
                dst += writeEscape(dst, b);
            } else {
                dst[0] = b;
                dst += 1;
            }
        }
        self.p = dst;
    }

    /// The escaping string writer: one pass from `from` that copies clean
    /// blocks in place and writes each escape where it stands.
    fn escapeBodyFrom(self: *Cursor, value: []const u8, from: usize) EncodeError!void {
        var i: usize = from;
        var run: usize = from;
        while (i + 32 <= value.len) {
            const block: @Vector(32, u8) = @bitCast(value[i..][0..32].*);
            const mask = specialMask32(block);
            if (mask == 0) {
                // A clean block after an escape still owes the bytes between
                // the last escape and this block.
                if (run < i) try self.appendBytes(value[run..i]);
                if (self.room() < 32) try self.refill(32);
                @as(*align(1) @Vector(32, u8), @ptrCast(self.p)).* = block;
                self.p += 32;
                i += 32;
                run = i;
                continue;
            }
            const end = i + 32;
            var bits = mask;
            while (bits != 0) {
                const pos = i + @as(usize, @ctz(bits));
                if (pos > run) try self.appendBytes(value[run..pos]);
                try self.putEscape(value[pos]);
                run = pos + 1;
                bits &= bits - 1;
            }
            i = end;
        }
        while (i + 8 <= value.len) {
            const word: u64 = @bitCast(value[i..][0..8].*);
            if (cleanWord(word)) {
                if (run < i) try self.appendBytes(value[run..i]);
                if (self.room() < 8) try self.refill(8);
                @as(*align(1) u64, @ptrCast(self.p)).* = word;
                self.p += 8;
                i += 8;
                run = i;
                continue;
            }
            const end = i + 8;
            while (i < end) : (i += 1) {
                const b = value[i];
                if (needsEscape(b)) {
                    if (i > run) try self.appendBytes(value[run..i]);
                    try self.putEscape(b);
                    run = i + 1;
                }
            }
        }
        while (i < value.len) : (i += 1) {
            const b = value[i];
            if (needsEscape(b)) {
                if (i > run) try self.appendBytes(value[run..i]);
                try self.putEscape(b);
                run = i + 1;
            }
        }
        if (run < value.len) try self.appendBytes(value[run..]);
    }

    /// Write one minimal escape at `p` and return its length.  The escape is
    /// one eight-byte table row, so there is no branch per escape form; the
    /// caller's room covers the whole store.
    inline fn writeEscape(p: [*]u8, b: u8) usize {
        const row = &escape_table[b];
        storeWord(p, @as(*align(1) const u64, @ptrCast(row)).*);
        return row[7];
    }

    /// One minimal escape through the cursor, with room for the eight-byte
    /// store the table writes.
    inline fn putEscape(self: *Cursor, b: u8) EncodeError!void {
        if (self.room() < 8) try self.refill(16);
        self.p += writeEscape(self.p, b);
    }
};

// ---------------------------------------------------------------------------
// Cycle and depth guard.
// ---------------------------------------------------------------------------

/// The identities of the containers currently open, outermost first.  A
/// container may not appear twice, and the stack may not exceed `max_depth`.
///
/// Each open identity is also linked into the bucket its address hashes to,
/// so a push tests for a repeat in constant time instead of scanning the
/// whole open stack.  Equal addresses share a bucket, and a repeat is exactly
/// a bucket-chain hit, so the test stays exact.  A bucket holds the index of
/// its most recent push; the chain is the stack order and only ever descends,
/// so the links cannot form a loop.
pub const Guard = struct {
    const bucket_count = 128;
    const no_index = std.math.maxInt(u16);

    ids: [max_depth]usize = undefined,
    /// The bucket each open container hashed to (high bits) and the previous
    /// stack index in that bucket (low bits), so a push stores one word and a
    /// pop does not repeat the mix its push already did.
    links: [max_depth]u32 = undefined,
    heads: [bucket_count]u16 = undefined,
    depth: usize = 0,

    pub fn reset(self: *Guard) void {
        self.depth = 0;
    }

    /// The bucket for one container address.  The low four bits of an
    /// allocation are structurally aligned away, so the hash starts above
    /// them and takes the top bits of a multiplicative mix.
    inline fn bucketOf(key: usize) usize {
        const mixed = (key >> 4) *% @as(usize, 0x9E37_79B9_7F4A_7C15);
        return @intCast(mixed >> 57);
    }

    /// Enter one container and return its stack index.  The heads are only
    /// stale at depth zero, so the first push of a document clears them and
    /// later pushes read the same depth they tested.
    pub inline fn push(self: *Guard, id: *const anyopaque) EncodeError!usize {
        if (self.depth >= max_depth) return error.DepthExceeded;
        if (self.depth == 0) self.prepareBuckets();
        const key = @intFromPtr(id);
        const bucket = bucketOf(key);
        var j = self.heads[bucket];
        while (@as(usize, j) < self.depth) : (j = @truncate(self.links[j])) {
            if (self.ids[j] == key) return error.CircularReference;
        }
        const index = self.depth;
        self.ids[index] = key;
        self.links[index] = (@as(u32, @intCast(bucket)) << 16) | @as(u32, self.heads[bucket]);
        self.heads[bucket] = @intCast(index);
        self.depth = index + 1;
        return index;
    }

    /// The first container of a document clears the bucket heads; a document
    /// with no container never touches them.
    noinline fn prepareBuckets(self: *Guard) void {
        @memset(self.heads[0..], no_index);
    }

    /// Remove the most recent push.  Pushes and pops are LIFO, so the entry
    /// that leaves is the most recent push into its bucket and sits at that
    /// bucket's head; the packed link names both.
    pub inline fn pop(self: *Guard) void {
        if (self.depth == 0) return;
        self.depth -= 1;
        const link = self.links[self.depth];
        self.heads[@as(usize, link >> 16)] = @truncate(link);
    }
};

// ---------------------------------------------------------------------------
// Scalar text.
// ---------------------------------------------------------------------------

const hex = "0123456789abcdef";

/// The eight-byte store for each byte that needs an escape, with its length
/// in the last byte: two-byte forms for the five short escapes, quote and
/// backslash, six-byte `\u00xx` for the rest of the control range.  A byte
/// whose row is all zero needs no escape.  The table is the escape writer's
/// whole branch: one aligned load, one store, and the length it returns.
const escape_table: [256][8]u8 = blk: {
    var table: [256][8]u8 = undefined;
    for (0..256) |i| table[i] = .{ 0, 0, 0, 0, 0, 0, 0, 0 };
    for (0..0x20) |i| {
        table[i] = .{ '\\', 'u', '0', '0', hex[i >> 4], hex[i & 0xf], 0, 6 };
    }
    table['"'] = .{ '\\', '"', 0, 0, 0, 0, 0, 2 };
    table['\\'] = .{ '\\', '\\', 0, 0, 0, 0, 0, 2 };
    table[0x08] = .{ '\\', 'b', 0, 0, 0, 0, 0, 2 };
    table[0x09] = .{ '\\', 't', 0, 0, 0, 0, 0, 2 };
    table[0x0a] = .{ '\\', 'n', 0, 0, 0, 0, 0, 2 };
    table[0x0c] = .{ '\\', 'f', 0, 0, 0, 0, 0, 2 };
    table[0x0d] = .{ '\\', 'r', 0, 0, 0, 0, 0, 2 };
    break :blk table;
};

/// Write `count` ASCII spaces at `p` without naming the C library's
/// `memset`.  Short indents use up to three volatile sixteen-byte stores
/// (callers reserve that slack); longer runs use volatile blocks so the
/// compiler cannot turn the loop into a library `memset` call.
pub inline fn writeSpaces(p: [*]u8, count: usize) void {
    const V16 = @Vector(16, u8); if (count == 0) return;
    const spaces: V16 = @splat(' ');
    if (count <= 16) {
        @as(*align(1) volatile V16, @ptrCast(p)).* = spaces;
        return;
    }
    if (count <= 32) {
        @as(*align(1) volatile V16, @ptrCast(p)).* = spaces;
        @as(*align(1) volatile V16, @ptrCast(p + 16)).* = spaces;
        return;
    }
    if (count <= 48) {
        @as(*align(1) volatile V16, @ptrCast(p)).* = spaces;
        @as(*align(1) volatile V16, @ptrCast(p + 16)).* = spaces;
        @as(*align(1) volatile V16, @ptrCast(p + 32)).* = spaces;
        return;
    }
    var i: usize = 0;
    while (i < count) : (i += 16) {
        @as(*align(1) volatile V16, @ptrCast(p + i)).* = spaces;
    }
}

/// Lexicographic byte order with eight-byte block compares, matching
/// `std.mem.order(u8, a, b) == .lt` on little-endian targets.
pub inline fn sliceLessThan(a: []const u8, b: []const u8) bool {
    const n = @min(a.len, b.len);
    if (n >= 8) {
        const x0 = @as(*align(1) const u64, @ptrCast(a.ptr)).*;
        const y0 = @as(*align(1) const u64, @ptrCast(b.ptr)).*;
        if (x0 != y0) {
            const index = @as(usize, @ctz(x0 ^ y0)) >> 3;
            return a[index] < b[index];
        }
        if (n > 8 and n <= 16) {
            const x1 = @as(*align(1) const u64, @ptrCast(a.ptr + n - 8)).*;
            const y1 = @as(*align(1) const u64, @ptrCast(b.ptr + n - 8)).*;
            if (x1 != y1) {
                const index = n - 8 + (@as(usize, @ctz(x1 ^ y1)) >> 3);
                return a[index] < b[index];
            }
            return a.len < b.len;
        }
        var i: usize = 8;
        while (i + 8 <= n) : (i += 8) {
            const x = @as(*align(1) const u64, @ptrCast(a.ptr + i)).*;
            const y = @as(*align(1) const u64, @ptrCast(b.ptr + i)).*;
            if (x != y) {
                const index = i + (@as(usize, @ctz(x ^ y)) >> 3);
                return a[index] < b[index];
            }
        }
        while (i < n) : (i += 1) {
            if (a[i] != b[i]) return a[i] < b[i];
        }
        return a.len < b.len;
    }
    if (n >= 4) {
        const x = @as(*align(1) const u32, @ptrCast(a.ptr)).*;
        const y = @as(*align(1) const u32, @ptrCast(b.ptr)).*;
        if (x != y) {
            const index = @as(usize, @ctz(x ^ y)) >> 3;
            return a[index] < b[index];
        }
        if (n > 4) {
            const x1 = @as(*align(1) const u32, @ptrCast(a.ptr + n - 4)).*;
            const y1 = @as(*align(1) const u32, @ptrCast(b.ptr + n - 4)).*;
            if (x1 != y1) {
                const index = n - 4 + (@as(usize, @ctz(x1 ^ y1)) >> 3);
                return a[index] < b[index];
            }
        }
        return a.len < b.len;
    }
    if (n >= 2) {
        const x = @as(*align(1) const u16, @ptrCast(a.ptr)).*;
        const y = @as(*align(1) const u16, @ptrCast(b.ptr)).*;
        if (x != y) {
            const index = @as(usize, @ctz(@as(u32, x ^ y))) >> 3;
            return a[index] < b[index];
        }
        if (n > 2) {
            const x1 = @as(*align(1) const u16, @ptrCast(a.ptr + n - 2)).*;
            const y1 = @as(*align(1) const u16, @ptrCast(b.ptr + n - 2)).*;
            if (x1 != y1) {
                const index = n - 2 + (@as(usize, @ctz(@as(u32, x1 ^ y1))) >> 3);
                return a[index] < b[index];
            }
        }
        return a.len < b.len;
    }
    if (n == 1 and a[0] != b[0]) return a[0] < b[0];
    return a.len < b.len;
}

/// Copy `src` to `dst` without naming the C library's `memcpy`: the
/// extension's dynamic surface is audited, and only `malloc` and `free` may
/// be unresolved outside CPython's own API.  The blocks are vector loads and
/// stores (the target has SSE2), so a document copy moves sixteen bytes per
/// instruction.
inline fn copyBytes(dst: [*]u8, src: []const u8) void {
    const V32 = @Vector(32, u8);
    const V16 = @Vector(16, u8);
    var i: usize = 0;
    while (i + 32 <= src.len) : (i += 32) {
        const block: V32 = @bitCast(src[i..][0..32].*);
        @as(*align(1) V32, @ptrCast(dst + i)).* = block;
    }
    if (i + 16 <= src.len) {
        const block: V16 = @bitCast(src[i..][0..16].*);
        @as(*align(1) V16, @ptrCast(dst + i)).* = block;
        i += 16;
    }
    if (i + 8 <= src.len) {
        @as(*align(1) u64, @ptrCast(dst + i)).* = @as(u64, @bitCast(src[i..][0..8].*));
        i += 8;
    }
    if (i + 4 <= src.len) {
        @as(*align(1) u32, @ptrCast(dst + i)).* = @as(u32, @bitCast(src[i..][0..4].*));
        i += 4;
    }
    if (i + 2 <= src.len) {
        @as(*align(1) u16, @ptrCast(dst + i)).* = @as(u16, @bitCast(src[i..][0..2].*));
        i += 2;
    }
    if (i < src.len) dst[i] = src[i];
}

/// Bit `n` is set when byte `n` of a 32-byte block needs an escape.
inline fn specialMask32(block: @Vector(32, u8)) u32 {
    const control = block < @as(@Vector(32, u8), @splat(0x20));
    const quote = block == @as(@Vector(32, u8), @splat('"'));
    const backslash = block == @as(@Vector(32, u8), @splat('\\'));
    return @bitCast(control | quote | backslash);
}

/// Store one four- or eight-byte block at an unaligned destination.
inline fn storeWord32(p: [*]u8, word: u32) void {
    @as(*align(1) u32, @ptrCast(p)).* = word;
}

inline fn storeWord(p: [*]u8, word: u64) void {
    @as(*align(1) u64, @ptrCast(p)).* = word;
}

const pow10 = [20]u64{
    1,
    10,
    100,
    1000,
    10000,
    100000,
    1000000,
    10000000,
    100000000,
    1000000000,
    10000000000,
    100000000000,
    1000000000000,
    10000000000000,
    100000000000000,
    1000000000000000,
    10000000000000000,
    100000000000000000,
    1000000000000000000,
    10000000000000000000,
};

/// The two-byte decimal spellings of `00` through `99`.
const dec_digits_lut: [200]u8 = blk: {
    var table: [200]u8 = undefined;
    var i: usize = 0;
    while (i < 100) : (i += 1) {
        table[i * 2] = '0' + @as(u8, @intCast(i / 10));
        table[i * 2 + 1] = '0' + @as(u8, @intCast(i % 10));
    }
    break :blk table;
};

/// Copy the two-digit spelling of `index` to `p`.
inline fn writePair(p: [*]u8, index: u32) void {
    const src = dec_digits_lut[index * 2 ..].ptr;
    @as(*align(1) u16, @ptrCast(p)).* = @as(*align(1) const u16, @ptrCast(src)).*;
}

/// Write `n < 10000` with no leading zero, and return the byte count.
inline fn write4(p: [*]u8, n: u32) usize {
    if (n < 100) {
        if (n < 10) {
            p[0] = '0' + @as(u8, @intCast(n));
            return 1;
        }
        writePair(p, n);
        return 2;
    }
    if (n < 1000) {
        p[0] = '0' + @as(u8, @intCast(n / 100));
        writePair(p + 1, n % 100);
        return 3;
    }
    writePair(p, n / 100);
    writePair(p + 2, n % 100);
    return 4;
}

/// Write `n < 10000` as exactly four digits.
inline fn write4Pad(p: [*]u8, n: u32) void {
    writePair(p, n / 100);
    writePair(p + 2, n % 100);
}

/// Decimal digit count of a `u64`: a base-2 logarithm scaled by log10(2)
/// gives a guess that one comparison against a power of ten corrects.
inline fn decimalDigitCount(v: u64) usize {
    const log2v: u32 = 63 - @clz(v | 1);
    var d: usize = @intCast((log2v * 1233) >> 12);
    if (v >= pow10[d + 1]) d += 1;
    return d + 1;
}

/// Bit `n` is set when byte `n` of a short block needs an escape.  The
/// minimum-width vector is wider than the machine word it replaces, and the
/// target's byte compares cost one instruction each.
inline fn specialMask8(block: @Vector(8, u8)) u8 {
    const control = block < @as(@Vector(8, u8), @splat(0x20));
    const quote = block == @as(@Vector(8, u8), @splat('"'));
    const backslash = block == @as(@Vector(8, u8), @splat('\\'));
    return @bitCast(control | quote | backslash);
}

/// The four-byte form of `specialMask8`.
inline fn specialMask4(block: @Vector(4, u8)) u4 {
    const control = block < @as(@Vector(4, u8), @splat(0x20));
    const quote = block == @as(@Vector(4, u8), @splat('"'));
    const backslash = block == @as(@Vector(4, u8), @splat('\\'));
    return @bitCast(control | quote | backslash);
}

/// An 8-byte block that contains no byte needing an escape.  Each comparison
/// is the usual byte-wise "has a byte below / equal to" bit trick, so a short
/// string is screened eight bytes at a time instead of byte by byte.
inline fn cleanWord(word: u64) bool {
    const low = word -% @as(u64, 0x2020202020202020);
    const below_32 = low & ~word & @as(u64, 0x8080808080808080);
    const quote = word ^ @as(u64, 0x2222222222222222);
    const has_quote = (quote -% @as(u64, 0x0101010101010101)) & ~quote & @as(u64, 0x8080808080808080);
    const slash = word ^ @as(u64, 0x5c5c5c5c5c5c5c5c);
    const has_slash = (slash -% @as(u64, 0x0101010101010101)) & ~slash & @as(u64, 0x8080808080808080);
    return (below_32 | has_quote | has_slash) == 0;
}

/// Copy the clean prefix of `value` to `out`.  A return of `len` means the
/// whole body is clean and written.  A return `< len` means an escape was
/// found at that index; for a body shorter than 16 bytes, zero may be returned
/// after a leading 4/8-byte prefix store.  The caller must therefore treat any
/// return `< len` as "rewrite the body from `out`", not as "nothing written".
/// Sixteen-byte blocks cover the block-aligned prefix and the overlapping tail;
/// shorter bodies use the 8/4-byte overlapping forms.
inline fn copyCleanPrefix(out: [*]u8, value: []const u8) usize {
    const len = value.len;
    if (len >= 16) {
        var i: usize = 0;
        while (i + 16 <= len) : (i += 16) {
            const block: @Vector(16, u8) = value[i..][0..16].*;
            if (specialMask(block) != 0) return i;
            out[i..][0..16].* = block;
        }
        if (i < len) {
            const start = len - 16;
            const tail: @Vector(16, u8) = value[start..][0..16].*;
            if (specialMask(tail) != 0) return start;
            out[start..][0..16].* = tail;
        }
        return len;
    }
    if (len >= 8) {
        const head: @Vector(8, u8) = value[0..8].*;
        if (specialMask8(head) != 0) return 0;
        @as(*align(1) @Vector(8, u8), @ptrCast(out)).* = head;
        if (len == 8) return len;
        const tail: @Vector(8, u8) = value[len - 8 ..][0..8].*;
        if (specialMask8(tail) != 0) return 0;
        @as(*align(1) @Vector(8, u8), @ptrCast(out + len - 8)).* = tail;
        return len;
    }
    if (len >= 4) {
        const head: @Vector(4, u8) = value[0..4].*;
        if (specialMask4(head) != 0) return 0;
        if (len == 4) {
            @as(*align(1) @Vector(4, u8), @ptrCast(out)).* = head;
            return len;
        }
        const tail: @Vector(4, u8) = value[len - 4 ..][0..4].*;
        if (specialMask4(tail) != 0) return 0;
        @as(*align(1) @Vector(4, u8), @ptrCast(out)).* = head;
        @as(*align(1) @Vector(4, u8), @ptrCast(out + len - 4)).* = tail;
        return len;
    }
    // A body shorter than one machine word is cheaper to test and copy byte
    // by byte than through the escape table's indexed load.
    var i: usize = 0;
    while (i < len) : (i += 1) {
        const b = value[i];
        if (b < 0x20 or b == '"' or b == '\\') return 0;
        out[i] = b;
    }
    return len;
}

/// Bit `n` is set when byte `n` of the block needs an escape.
inline fn specialMask(block: @Vector(16, u8)) u16 {
    const control = block < @as(@Vector(16, u8), @splat(0x20));
    const quote = block == @as(@Vector(16, u8), @splat('"'));
    const backslash = block == @as(@Vector(16, u8), @splat('\\'));
    return @bitCast(control | quote | backslash);
}

inline fn needsEscape(b: u8) bool {
    return escape_table[b][7] != 0;
}

// ---------------------------------------------------------------------------
// Encoder.
// ---------------------------------------------------------------------------

const ContainerKind = enum { array, object };

pub const Encoder = struct {
    buf: Buffer = .{},
    guard: Guard = .{},
    kinds: [max_depth]ContainerKind = undefined,
    /// Whether the open container at the same depth has written an item.
    has_items: [max_depth]bool = undefined,
    opts: Options = .{},

    pub fn deinit(self: *Encoder) void {
        self.buf.deinit();
    }

    inline fn open(
        self: *Encoder,
        id: *const anyopaque,
        kind: ContainerKind,
        comptime pretty: bool,
    ) EncodeError!void {
        const depth = try self.guard.push(id);
        self.kinds[depth] = kind;
        // Only the pretty writer ever reads this slot back.
        if (comptime pretty) {
            if (self.opts.indent_2) self.has_items[depth] = false;
        }
    }

    inline fn top(self: *Encoder, kind: ContainerKind) EncodeError!usize {
        if (self.guard.depth == 0) return error.UnbalancedContainer;
        const depth = self.guard.depth - 1;
        if (self.kinds[depth] != kind) return error.UnbalancedContainer;
        return depth;
    }

    /// Close the open container at the current depth and return it: the kind
    /// must match, the guard entry leaves, and a pretty-printed container
    /// indents its bracket.  Keeping the three steps one call shares the
    /// depth load between the check and the pop.
    inline fn close(
        self: *Encoder,
        c: *Cursor,
        kind: ContainerKind,
        comptime pretty: bool,
    ) EncodeError!usize {
        const depth = try self.top(kind);
        self.guard.pop();
        if (comptime pretty) {
            if (self.opts.indent_2 and self.has_items[depth]) try c.putNewlineIndent(depth * 2);
        }
        if (c.room() == 0) try c.refill(scalar_room);
        return depth;
    }

    /// Cursor forms of the container brackets: the opening and closing byte
    /// go through the container's own write head, so they cost no buffer
    /// length round trip.
    pub inline fn beginArrayAt(
        self: *Encoder,
        c: *Cursor,
        id: *const anyopaque,
        comptime pretty: bool,
    ) EncodeError!void {
        try self.open(id, .array, pretty);
        if (c.room() == 0) try c.refill(scalar_room);
        c.p[0] = '[';
        c.p += 1;
    }

    pub inline fn endArrayAt(self: *Encoder, c: *Cursor, comptime pretty: bool) EncodeError!void {
        _ = try self.close(c, .array, pretty);
        c.p[0] = ']';
        c.p += 1;
    }

    pub inline fn beginObjectAt(
        self: *Encoder,
        c: *Cursor,
        id: *const anyopaque,
        comptime pretty: bool,
    ) EncodeError!void {
        try self.open(id, .object, pretty);
        if (c.room() == 0) try c.refill(scalar_room);
        c.p[0] = '{';
        c.p += 1;
    }

    pub inline fn endObjectAt(self: *Encoder, c: *Cursor, comptime pretty: bool) EncodeError!void {
        _ = try self.close(c, .object, pretty);
        c.p[0] = '}';
        c.p += 1;
    }

    pub inline fn nullValue(self: *Encoder) EncodeError!void {
        try self.buf.appendSlice("null");
    }

    pub inline fn boolValue(self: *Encoder, value: bool) EncodeError!void {
        try self.buf.appendSlice(if (value) "true" else "false");
    }

    /// Decimal spelling of an integer whose magnitude is one `u64`, written
    /// straight into the output buffer after one capacity check.
    pub inline fn intMagnitude(self: *Encoder, negative: bool, magnitude: u64) EncodeError!void {
        if (self.opts.strict_integer and magnitude > max_strict_integer) return error.StrictInteger;
        try self.buf.appendInt(negative, magnitude);
    }

    /// `value` is base-10 ASCII, already converted by the interpreter.
    pub fn intDecimal(self: *Encoder, value: []const u8) EncodeError!void {
        if (self.opts.strict_integer and !decimalWithin53(value)) return error.StrictInteger;
        try self.buf.appendSlice(value);
    }

    /// Shortest round-trip scientific form: the token always contains an
    /// exponent, so `loads` returns a `float` for `0e0` and `-0e0` too.
    pub fn floatValue(self: *Encoder, value: f64) EncodeError!void {
        if (!std.math.isFinite(value)) return error.NonFiniteFloat;
        if (try self.buf.appendShortFloat(value)) return;
        var tmp: [64]u8 = undefined;
        const text = std.fmt.float.render(&tmp, value, .{ .mode = .scientific }) catch
            return error.NoMemory;
        try self.buf.appendSlice(text);
    }

    /// The text of a `str` written through the same cursor writer every
    /// container item uses; the caller's buffer may grow under an owner.
    pub fn stringValue(self: *Encoder, value: []const u8) EncodeError!void {
        var c = Cursor.init(&self.buf);
        try c.putString(value);
        c.sync();
    }
};
