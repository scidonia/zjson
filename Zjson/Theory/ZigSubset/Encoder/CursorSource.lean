/-
The shipped encoder's `Cursor` writers (`python/src/zigolean_dumps.zig:542-629`)
over M1, against the buffer vocabulary of `Encoder.Externs`.

The cursor is bookkeeping over the buffer's inline/heap byte span plus the bytes
written past its recorded length and not yet synced.  The source keeps raw
byte pointers `p`/`end`; because no writer in this slice moves the base between
refills, the pair becomes the logical `used`/`cap` pair and `p == end` is
`used = cap` (`cursor_room_zero_iff`).  `refill` consumes the growth contract
`BufferEnsureFullTarget` rather than the growth implementation, which is what
lets the cursor be proved before `BufferSource`.

Pinned slices (whole file `python/src/zigolean_dumps.zig`, sha256
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`):
`init` `:547-549` (`9ca0768a…26a6`), `room` `:551-553` (`d87f9420…6cd`),
`sync` `:556-558` (`de68b17d…fb0`), `reacquire` `:563-566`
(`1dcbce03…27f`), `refill` `:569-574` (`68eb5e7b…ef67`), `putByte`
`:576-580` (`a1f55e3c…80c5`), `putNewlineIndent` `:583-589`
(`19bdd809…ea49`), `appendBytes` `:593-598` (`21a6f1bd…7f92`),
`putUnchecked` `:601-604` (`2d08defd…d1f`), `putIntUnchecked` `:610-616`
(`6f989698…5f3`), `putBoolUnchecked` `:618-624` (`b2bfb65e…baf`),
`putNullUnchecked` `:626-629` (`1022e952…084`), `putFloatUnchecked`
`:631-638` (`6552feb1…92f2`), `putFloat` `:641-652` (`a4bcb5a5…9e3`),
`putEscape` `:849-852` (`9242ae51…957b`).

Facts the committed growth postcondition does not state are named rather than
assumed, in `EnsureFrame`: the memory stays well formed, the new heap span is a
writable byte view, the capacity stays inside the word, and an admitted growth
request never silently refuses.  `BufferHeapWritable` is the shared heap-span
byte-view fact from `Encoder.Externs`.  The address-space side of an ensure
request is an explicit hypothesis of each caller (`c.used + want < 2 ^ 64`),
because the committed postcondition does not bound the capacity.  All are
hypotheses, never axioms.
-/
import Zjson.Theory.ZigSubset.Encoder.Externs
import Zjson.Theory.ZigSubset.Encoder.IntSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned cursor source slices -/

/-- Exact text of `Cursor.refill` (`python/src/zigolean_dumps.zig:569-574`),
sha256 `68eb5e7b…ef67`. -/
def refillSourceText : String :=
  "    pub fn refill(self: *Cursor, want: usize) EncodeError!void {\n" ++
  "        self.sync();\n" ++
  "        if (self.buf.cap - self.buf.len < want) try self.buf.ensure(want);\n" ++
  "        self.p = self.buf.base() + self.buf.len;\n" ++
  "        self.end = self.buf.base() + self.buf.cap;\n" ++
  "    }\n"

def refillSha256 : String :=
  "68eb5e7bd84c73c72fd1d532498b0f16417c2c2ddc80c8ad631f386ed751ef67"

/-- Exact text of `Cursor.putByte` (`:576-580`), sha256 `a1f55e3c…80c5`. -/
def putByteSourceText : String :=
  "    pub inline fn putByte(self: *Cursor, b: u8) EncodeError!void {\n" ++
  "        if (self.p == self.end) try self.refill(16);\n" ++
  "        self.p[0] = b;\n" ++
  "        self.p += 1;\n" ++
  "    }\n"

def putByteSha256 : String :=
  "a1f55e3c3b65bf2f64c915c99cb9123d41a3316bbbf93fa756177240aa8e80c5"

/-- Exact text of `Cursor.appendBytes` (`:593-598`), sha256 `21a6f1bd…7f92`. -/
def appendBytesSourceText : String :=
  "    pub fn appendBytes(self: *Cursor, s: []const u8) EncodeError!void {\n" ++
  "        if (s.len == 0) return;\n" ++
  "        if (s.len > self.room()) try self.refill(s.len);\n" ++
  "        copyBytes(self.p, s);\n" ++
  "        self.p += s.len;\n" ++
  "    }\n"

def appendBytesSha256 : String :=
  "21a6f1bd107e57203babd897fce479558ab65ea8ab25263e391a9d1ef32a7f92"

/-- Exact text of `Cursor.init` (`python/src/zigolean_dumps.zig:547-549`),
sha256 `9ca0768a…26a6`. -/
def initSourceText : String :=
  "    pub inline fn init(buf: *Buffer) Cursor {\n" ++
  "        return .{ .buf = buf, .p = buf.base() + buf.len, .end = buf.base() + buf.cap };\n" ++
  "    }\n"

def initSha256 : String :=
  "9ca0768ac9ec8421d2355727ea1236ee4439c628e8c5978f09ba2ab2cdfe26a6"

/-- Exact text of `Cursor.room` (`:551-553`), sha256 `d87f9420…6cd`. -/
def roomSourceText : String :=
  "    pub inline fn room(self: *const Cursor) usize {\n" ++
  "        return @intFromPtr(self.end) - @intFromPtr(self.p);\n" ++
  "    }\n"

def roomSha256 : String :=
  "d87f9420e88c3d476c24584f14952ebd983df07c44e5e14565c4aea04ff7b6cd"

/-- Exact text of `Cursor.sync` (`:556-558`), sha256 `de68b17d…fb0`. -/
def syncSourceText : String :=
  "    pub inline fn sync(self: *Cursor) void {\n" ++
  "        self.buf.len = @intFromPtr(self.p) - @intFromPtr(self.buf.baseConst());\n" ++
  "    }\n"

def syncSha256 : String :=
  "de68b17d570bb87630fdc5b9b36c11807a31e0fa3963cb8c4820254270841fb0"

/-- Exact text of `Cursor.reacquire` (`:563-566`), sha256 `1dcbce03…27f`. -/
def reacquireSourceText : String :=
  "    pub inline fn reacquire(self: *Cursor) void {\n" ++
  "        self.p = self.buf.base() + self.buf.len;\n" ++
  "        self.end = self.buf.base() + self.buf.cap;\n" ++
  "    }\n"

def reacquireSha256 : String :=
  "1dcbce032a46e0265ad296aa9c3172d34dc655d728c8f3f1c0877c0f52dd627f"

/-- Exact text of `Cursor.putNewlineIndent` (`:583-589`), sha256
`19bdd809…ea49`. -/
def putNewlineIndentSourceText : String :=
  "    pub inline fn putNewlineIndent(self: *Cursor, width: usize) EncodeError!void {\n" ++
  "        const need = width + 64;\n" ++
  "        if (self.room() < need) try self.refill(need);\n" ++
  "        self.p[0] = '\\n';\n" ++
  "        if (width != 0) writeSpaces(self.p + 1, width);\n" ++
  "        self.p += width + 1;\n" ++
  "    }\n"

def putNewlineIndentSha256 : String :=
  "19bdd809f9044ecbbac4912f801639946478c8a23747c99831e667145e3fea49"

/-- Exact text of `Cursor.putUnchecked` (`:601-604`), sha256
`2d08defd…d1f`. -/
def putUncheckedSourceText : String :=
  "    pub inline fn putUnchecked(self: *Cursor, s: []const u8) void {\n" ++
  "        copyBytes(self.p, s);\n" ++
  "        self.p += s.len;\n" ++
  "    }\n"

def putUncheckedSha256 : String :=
  "2d08defd3e79ddaf4bc6f07825e94e2731c023ae3659efebf1feffd5ad656d1f"

/-- Exact text of `Cursor.putIntUnchecked` (`:610-616`), sha256
`6f989698…5f3`. -/
def putIntUncheckedSourceText : String :=
  "    pub inline fn putIntUnchecked(self: *Cursor, negative: bool, magnitude: u64) void {\n" ++
  "        if (magnitude <= max_u32) {\n" ++
  "            self.p += writeDigits32(self.p, negative, @intCast(magnitude));\n" ++
  "        } else {\n" ++
  "            self.p += writeDigits(self.p, negative, magnitude);\n" ++
  "        }\n" ++
  "    }\n"

def putIntUncheckedSha256 : String :=
  "6f989698e23018df62e4219c25ba2a79089c5d83dbe9a78e8f91b6793f65d5f3"

/-- Exact text of `Cursor.putBoolUnchecked` (`:618-624`), sha256
`b2bfb65e…baf`. -/
def putBoolUncheckedSourceText : String :=
  "    pub inline fn putBoolUnchecked(self: *Cursor, value: bool) void {\n" ++
  "        // Both spellings fit one word; the trailing zero bytes are never part\n" ++
  "        // of the output.\n" ++
  "        const pattern: u64 = if (value) 0x00000000_65757274 else 0x00000065_736c6166;\n" ++
  "        storeWord(self.p, pattern);\n" ++
  "        self.p += if (value) 4 else 5;\n" ++
  "    }\n"

def putBoolUncheckedSha256 : String :=
  "b2bfb65e09eabc9c4ba98fdf355afc0de3f54d8bdd924ae3adec37b323ec3baf"

/-- Exact text of `Cursor.putNullUnchecked` (`:626-629`), sha256
`1022e952…084`. -/
def putNullUncheckedSourceText : String :=
  "    pub inline fn putNullUnchecked(self: *Cursor) void {\n" ++
  "        storeWord32(self.p, 0x6c6c756e);\n" ++
  "        self.p += 4;\n" ++
  "    }\n"

def putNullUncheckedSha256 : String :=
  "1022e952be1bf9b4700e0125fbcc48020f3607cc6eda0ea2c1c596a3707f6084"

/-- Exact text of `Cursor.putFloatUnchecked` (`:631-638`), sha256
`6552feb1…92f2`. -/
def putFloatUncheckedSourceText : String :=
  "    pub fn putFloatUnchecked(self: *Cursor, value: f64) EncodeError!void {\n" ++
  "        if (!std.math.isFinite(value)) return error.NonFiniteFloat;\n" ++
  "        if (writeShortFloat(self.p, value)) |len| {\n" ++
  "            self.p += len;\n" ++
  "            return;\n" ++
  "        }\n" ++
  "        try self.putFloat(value);\n" ++
  "    }\n"

def putFloatUncheckedSha256 : String :=
  "6552feb1d51d5f10239b8c8e20010c2e295c0766e2d2a8e67a3024a9133892f2"

/-- Exact text of `Cursor.putFloat` (`:641-652`), sha256 `a4bcb5a5…9e3`. -/
def putFloatSourceText : String :=
  "    pub fn putFloat(self: *Cursor, value: f64) EncodeError!void {\n" ++
  "        if (!std.math.isFinite(value)) return error.NonFiniteFloat;\n" ++
  "        if (self.room() < max_short_float) try self.refill(max_short_float);\n" ++
  "        if (writeShortFloat(self.p, value)) |len| {\n" ++
  "            self.p += len;\n" ++
  "            return;\n" ++
  "        }\n" ++
  "        var tmp: [64]u8 = undefined;\n" ++
  "        const text = std.fmt.float.render(&tmp, value, .{ .mode = .scientific }) catch\n" ++
  "            return error.NoMemory;\n" ++
  "        try self.appendBytes(text);\n" ++
  "    }\n"

def putFloatSha256 : String :=
  "a4bcb5a54934ee15a6de8ed85f9e369a657e6ae671b685e8b4c1f2097d91a9e3"

/-- Exact text of `Cursor.putEscape` (`:849-852`), sha256 `9242ae51…957b`. -/
def putEscapeSourceText : String :=
  "    inline fn putEscape(self: *Cursor, b: u8) EncodeError!void {\n" ++
  "        if (self.room() < 8) try self.refill(16);\n" ++
  "        self.p += writeEscape(self.p, b);\n" ++
  "    }\n"

def putEscapeSha256 : String :=
  "9242ae51f5588a6533853d0b9ac6adbb3f6d4bf238160479f3f9a90defcb957b"

/-! ## Explicit growth hypotheses -/

/-- The facts a growth step must keep that the committed growth postcondition
does not state: the resulting memory is well formed, the heap span stays a
writable byte view, the capacity stays inside the word, and the operation never
silently refuses an admitted request. -/
structure EnsureFrame (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) : Prop where
  wf : ∀ m b extra m' b', m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    ensure m b extra = some (m', b') → m'.WF
  writable : ∀ m b extra m' b', m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    BufferHeapWritable b → ensure m b extra = some (m', b') → BufferHeapWritable b'
  capBound : ∀ m b extra m' b', m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    ensure m b extra = some (m', b') → b'.cap < 2 ^ 64
  total : ∀ m b extra, m.WF → BufferWellFormed m b → b.len + extra < 2 ^ 64 →
    ∃ r, ensure m b extra = some r

/-- A capacity-clamping step inhabits `EnsureFrame`: it never refuses, leaves the
memory and the heap span alone, and records a capacity inside the word.  The
identity step cannot inhabit it, because `capBound` would then demand
`b.cap < 2 ^ 64` of an arbitrary buffer's capacity. -/
def ensureClamp (m : Mem) (b : BufferState) (_extra : Nat) : Option (Mem × BufferState) :=
  some (m, { b with cap := Nat.min b.cap 1024 })

theorem witness_ensureFrame : EnsureFrame ensureClamp where
  wf := by
    intro m b extra m' b' hwf hb hne h
    simp only [ensureClamp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact hwf
  writable := by
    intro m b extra m' b' hwf hb hne hbw h
    simp only [ensureClamp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hbw
  capBound := by
    intro m b extra m' b' hwf hb hne h
    simp only [ensureClamp, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only
    have hle : Nat.min b.cap 1024 ≤ 1024 := Nat.min_le_right _ _
    omega
  total := by
    intro m b extra hwf hb hne
    exact ⟨(m, { b with cap := Nat.min b.cap 1024 }), rfl⟩

/-! ## Buffer byte plumbing -/

@[simp] theorem bufferByte_update_len (m : Mem) (b : BufferState) (l k : Nat) :
    BufferByte m { b with len := l } k = BufferByte m b k := by
  cases b
  rfl

@[simp] theorem bufferInit_update_len (m : Mem) (b : BufferState) (l k : Nat) :
    BufferInit m { b with len := l } k = BufferInit m b k := by
  cases b
  rfl

theorem bufferWellFormed_sync {m : Mem} {b : BufferState} {u : Nat}
    (hb : BufferWellFormed m b) (hu : u ≤ b.cap)
    (hinit : ∀ k, k < u → BufferInit m b k) :
    BufferWellFormed m { b with len := u } where
  lenLeCap := hu
  inlineCap := hb.inlineCap
  heapLive := hb.heapLive
  heapOffset := hb.heapOffset
  heapExtent := hb.heapExtent
  heapPrefixInitialized := by
    intro p c hp hc hgen k hk
    have hp' : b.heap = some p := by simpa using hp
    have hbi : BufferInit m b k := hinit k hk
    simp only [BufferInit, hp'] at hbi
    obtain ⟨c', hc', _, hinit'⟩ := hbi
    have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
    rw [hcc] at hinit'
    exact hinit'

/-! ## List plumbing for the cursor contents -/

theorem getD_append_left {a b : List UInt8} {k : Nat} (hk : k < a.length) :
    (a ++ b).getD k 0 = a.getD k 0 := by
  induction a generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => simpa using ih (by simpa using hk)

theorem getD_append_right {a b : List UInt8} {k : Nat} :
    (a ++ b).getD (a.length + k) 0 = b.getD k 0 := by
  induction a generalizing k with
  | nil => simp
  | cons x xs ih =>
      have hlen : (x :: xs).length + k = xs.length + k + 1 := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih

/-! ## Writing through the buffer heap span -/

private theorem writeBytes_point_other {c : Cell} {base v n j : Nat}
    (hj : ¬ (j < base + n ∧ base ≤ j)) :
    (c.writeBytes base v n).bytes j = c.bytes j ∧
      ((c.writeBytes base v n).init j = c.init j) := by
  simp [Cell.writeBytes, hj]

/-- A single buffer byte write at index `k` leaves the byte and initialization
entry at every other index alone, and leaves the recorded heap span alone. -/
theorem setByte_frame {m : Mem} {b : BufferState} {k j : Nat} {x : UInt8}
    {m' : Mem} {b' : BufferState}
    (hbw : BufferHeapWidth b) (h : setByte m b k x = some (m', b')) (hj : j ≠ k) :
    b'.heap = b.heap ∧
      (BufferByte m' b' j = BufferByte m b j ∧
        (BufferInit m b j → BufferInit m' b' j)) := by
  cases hb : b.heap with
  | none =>
      simp only [setByte, hb] at h
      cases h
      refine ⟨?_, ?_, ?_⟩
      · simp [hb]
      · by_cases hjk : j = k
        · exact absurd hjk hj
        · simp [BufferByte, hb, hjk]
      · intro hbi
        simpa [BufferInit, hb] using hbi
  | some p =>
      simp only [setByte, hb] at h
      cases hs : p.store? m k x.toNat with
      | error e =>
          simp only [hs] at h
          cases h
      | ok m2 =>
          simp only [hs] at h
          have hpair : (m2, b) = (m', b') := Option.some.inj h
          have hm' : m' = m2 := (Prod.mk.inj hpair).1.symm
          have hb' : b' = b := (Prod.mk.inj hpair).2.symm
          subst hm'
          obtain ⟨c, hc, hconst, hgen, hbnd, hm2⟩ := Ptr.store?_ok_shape hs
          have hwid : p.width = 1 := hbw p hb
          subst hm2
          have hcell : (m.setCell p.prov.id (c.writeBytes (p.offset + k * p.width) x.toNat p.width)).cells
              p.prov.id = some (c.writeBytes (p.offset + k * p.width) x.toNat p.width) := by
            simp [Mem.setCell]
          have hnot : ¬ (p.offset + j < p.offset + k * p.width + p.width ∧
              p.offset + k * p.width ≤ p.offset + j) := by
            rw [hwid]; omega
          obtain ⟨hbts, hinit⟩ := writeBytes_point_other
            (c := c) (base := p.offset + k * p.width) (v := x.toNat) (n := p.width)
            (j := p.offset + j) hnot
          have hgen' : (c.writeBytes (p.offset + k * p.width) x.toNat p.width).gen = c.gen :=
            Cell.writeBytes_gen c _ _ _
          refine ⟨?_, ?_, ?_⟩
          · rw [hb']; exact hb
          · simp only [BufferByte, hb', hb, hc, hcell, hgen', hgen, hbts]
          · intro hbi
            simp only [BufferInit, hb] at hbi
            obtain ⟨c', hc', hgen'', hinit'⟩ := hbi
            have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
            rw [hcc] at hgen'' hinit'
            rw [hb']
            unfold BufferInit
            rw [hb]
            exact ⟨c.writeBytes (p.offset + k * p.width) x.toNat p.width, hcell,
              by rw [hgen']; exact hgen'', by rw [hinit]; exact hinit'⟩

/-- The multi-byte write leaves the initialization entry at every index outside
the written range initialized. -/
theorem setBytes_init_frame {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    {m' : Mem} {b' : BufferState} (hbw : BufferHeapWidth b)
    (h : setBytes m b k bs = some (m', b'))
    {j : Nat} (hj : ∀ i, i < bs.length → j ≠ k + i) :
    BufferInit m b j → BufferInit m' b' j := by
  induction bs generalizing m b k with
  | nil =>
      cases h
      exact id
  | cons x xs ih =>
      cases hs : setByte m b k x with
      | none =>
          have h1 : setBytes m b k (x :: xs) = none := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          cases h
      | some r =>
          obtain ⟨m1, b1⟩ := r
          have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          have hstep : b1.heap = b.heap ∧
              BufferByte m1 b1 j = BufferByte m b j ∧
              (BufferInit m b j → BufferInit m1 b1 j) :=
            setByte_frame hbw hs (by
              intro he
              exact hj 0 (by simp) (by simpa using he))
          have hbw1 : BufferHeapWidth b1 := by
            intro p hp
            exact hbw p (by rw [← hstep.1]; exact hp)
          intro hbi
          exact ih hbw1 h (by
            intro i hi he
            exact hj (i + 1) (by simp [hi]) (by omega)) (hstep.2.2 hbi)

/-! ## Cursor state -/

/-- `self.buf.len = ptr(self.p) - ptr(base)`. -/
def syncM (m : Mem) (c : CursorState) : Mem × CursorState :=
  (m, { buf := { c.buf with len := c.used }, pending := 0 })

@[simp] theorem syncM_buf (m : Mem) (c : CursorState) :
    (syncM m c).2.buf = { c.buf with len := c.used } := rfl

@[simp] theorem syncM_pending (m : Mem) (c : CursorState) :
    (syncM m c).2.pending = 0 := rfl

@[simp] theorem syncM_used (m : Mem) (c : CursorState) :
    (syncM m c).2.used = c.used := by
  simp [CursorState.used, syncM]

/-- `CursorBytes` is insensitive to how the pending count is split, as long as
the logical head is the same. -/
theorem cursorBytes_congr {m : Mem} {c c' : CursorState} {bs : List UInt8}
    (h : CursorBytes m c bs) (hb : c'.buf = c.buf) (hu : c'.used = c.used) :
    CursorBytes m c' bs := by
  refine ⟨?_, ?_⟩
  · rw [h.1, hu]
  · intro k hk
    rw [hu] at hk
    rw [hb]
    exact h.2 k hk

/-- Cursor well-formedness is insensitive to how the pending count is split. -/
theorem cursorWellFormed_congr {m : Mem} {c c' : CursorState}
    (h : CursorWellFormed m c) (hb : c'.buf = c.buf) (hu : c'.used = c.used) :
    CursorWellFormed m c' where
  buffer := by rw [hb]; exact h.buffer
  fits := by rw [hu, hb]; exact h.fits

/-- Appending `s` at the cursor's write head gives the cursor holding
`bs ++ s`. -/
theorem cursorBytes_append {m m' : Mem} {c : CursorState} {b' : BufferState}
    {bs s : List UInt8}
    (hbytes : CursorBytes m c bs)
    (huse : c.used ≤ c.buf.cap)
    (hlen : b'.len = c.buf.len)
    (hcap : b'.cap = c.buf.cap)
    (hbyte : ∀ i, i < s.length → BufferByte m' b' (c.used + i) = s.getD i 0 ∧
      BufferInit m' b' (c.used + i))
    (houtB : ∀ j, j < c.buf.cap → (∀ i, i < s.length → j ≠ c.used + i) →
      BufferByte m' b' j = BufferByte m c.buf j)
    (houtI : ∀ j, j < c.buf.cap → (∀ i, i < s.length → j ≠ c.used + i) →
      (BufferInit m c.buf j → BufferInit m' b' j)) :
    CursorBytes m' { buf := b', pending := c.pending + s.length } (bs ++ s) := by
  have hused : bs.length = c.buf.len + c.pending := hbytes.1
  refine ⟨?_, ?_⟩
  · simp only [CursorState.used, List.length_append]
    omega
  · intro k hk
    simp only [CursorState.used] at hk
    rcases Nat.lt_or_ge k c.used with hlt | hge
    · have hcapk : k < c.buf.cap := by omega
      have hout : ∀ i, i < s.length → k ≠ c.used + i := by omega
      refine ⟨?_, ?_⟩
      · rw [houtB k hcapk hout, (hbytes.2 k hlt).1]
        exact (getD_append_left (by rw [hbytes.1]; exact hlt)).symm
      · exact houtI k hcapk hout (hbytes.2 k hlt).2
    · obtain ⟨i, hi⟩ : ∃ i, k = c.used + i := ⟨k - c.used, by omega⟩
      subst hi
      have hi' : i < s.length := by
        simp only [CursorState.used] at hk
        omega
      refine ⟨?_, ?_⟩
      · rw [hbyte i hi' |>.1, ← hbytes.1]
        exact (getD_append_right (a := bs) (b := s) (k := i)).symm
      · exact (hbyte i hi').2

/-- The room a cursor has bounds every write index of a reservation. -/
theorem used_add_lt_cap {c : CursorState} (hfit : c.used ≤ c.buf.cap) {n i : Nat}
    (hn : n ≤ c.room) (hi : i < n) : c.used + i < c.buf.cap := by
  simp only [CursorState.room] at hn
  omega

theorem sync_spec {m : Mem} {c : CursorState} {bs : List UInt8}
    (h : CursorBytes m c bs) :
    BufferBytes m (syncM m c).2.buf bs ∧ (syncM m c).2.pending = 0 := by
  refine ⟨⟨?_, ?_⟩, rfl⟩
  · show (syncM m c).2.buf.len = bs.length
    rw [show (syncM m c).2.buf.len = c.used from rfl]
    exact h.1.symm
  · intro k hk
    simp only [syncM] at hk ⊢
    exact h.2 k hk

/-! ## `reacquire` -/

/-- `self.p = buf.base() + buf.len`, i.e. the head the recorded length names. -/
def reacquireM (c : CursorState) : CursorState :=
  { buf := c.buf, pending := 0 }

theorem reacquire_spec {m : Mem} {c : CursorState} {bs : List UInt8}
    (hb : BufferWellFormed m c.buf) (hp : c.pending = 0) (h : CursorBytes m c bs) :
    CursorWellFormed m (reacquireM c) ∧ CursorBytes m (reacquireM c) bs := by
  refine ⟨⟨hb, ?_⟩, ?_, ?_⟩
  · simp only [reacquireM, CursorState.used]
    exact hb.lenLeCap
  · simpa [reacquireM, CursorState.used, hp] using h.1
  · intro k hk
    simp only [reacquireM, CursorState.used] at hk ⊢
    exact h.2 k (by simpa [CursorState.used, hp] using hk)

/-! ## The `p == end` test -/

theorem cursor_room_zero_iff {c : CursorState} (h : c.used ≤ c.buf.cap) :
    c.room = 0 ↔ c.used = c.buf.cap := by
  simp only [CursorState.room]
  omega

/-! ## `refill` -/

/-- `sync; if (cap - len < want) ensure(want); p = base + len; end = base + cap`. -/
def refillM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (want : Nat) : Option (Mem × CursorState) :=
  if (syncM m c).2.buf.cap - (syncM m c).2.buf.len < want then
    (ensure m (syncM m c).2.buf want).map (fun r => (r.1, { buf := r.2, pending := 0 }))
  else some (m, (syncM m c).2)

theorem syncM_wellFormed {m : Mem} {c : CursorState} {bs : List UInt8}
    (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs) :
    BufferWellFormed m (syncM m c).2.buf := by
  have h := bufferWellFormed_sync hc.buffer hc.fits (fun k hk => (hbytes.2 k hk).2)
  simpa [syncM] using h

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound`; not `EnsureFrame.total`. -/
theorem refill_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {want : Nat} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + want < 2 ^ 64)
    (h : refillM ensure m c want = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' bs ∧
      BufferHeapWritable c'.buf ∧ c'.pending = 0 ∧ want ≤ c'.room := by
  have hc1wf : CursorWellFormed m (syncM m c).2 := by
    refine ⟨syncM_wellFormed hc hbytes, ?_⟩
    simpa [syncM, CursorState.used] using hc.fits
  have hbytes1 : CursorBytes m (syncM m c).2 bs := by
    refine ⟨?_, ?_⟩
    · simpa [syncM, CursorState.used] using hbytes.1
    · intro k hk
      have hk' : k < c.used := by simpa [syncM, CursorState.used] using hk
      simpa [syncM] using hbytes.2 k hk'
  have hbw1 : BufferHeapWritable (syncM m c).2.buf := by
    intro p hp
    exact hbw p (by simpa [syncM] using hp)
  have hlen_sync : (syncM m c).2.buf.len = c.used := rfl
  unfold refillM at h
  by_cases hlt : (syncM m c).2.buf.cap - (syncM m c).2.buf.len < want
  · rw [if_pos hlt] at h
    obtain ⟨r, hr, hval⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m1, b1⟩ := r
    cases hval
    have hneed' : (syncM m c).2.buf.len + want < 2 ^ 64 := by
      rw [hlen_sync]
      exact hneed
    have hlenle : (syncM m c).2.buf.len ≤ (syncM m c).2.buf.cap := by
      simpa [CursorState.used, syncM] using hc1wf.fits
    have hpost :=
      hEnsure m (syncM m c).2.buf want m1 b1 hwf hc1wf.buffer
        (bufferHeapWidth_of_writable hbw1) hneed' hr
    simp only [BufferEnsurePostFull] at hpost
    have hcore : BufferEnsurePost m (syncM m c).2.buf want m1 b1 := hpost.1
    have hprefix : ∀ k, k < (syncM m c).2.buf.len →
        BufferByte m1 b1 k = BufferByte m (syncM m c).2.buf k := hpost.2.1
    have hprefixInit : ∀ k, k < (syncM m c).2.buf.len →
        BufferInit m1 b1 k := hpost.2.2.1
    simp only [BufferEnsurePost] at hcore
    obtain ⟨hcapneed, hlen, hcapmono, hwfBuf, hstor, hheap⟩ :=
      hcore hneed' hlenle hc1wf.buffer.inlineCap
    have hwf1 : m1.WF :=
      hFrame.wf m (syncM m c).2.buf want m1 b1 hwf hc1wf.buffer hneed' hr
    have hbwOut : BufferHeapWritable b1 :=
      hFrame.writable m (syncM m c).2.buf want m1 b1 hwf hc1wf.buffer hneed' hbw1 hr
    refine ⟨hwf1, ⟨hwfBuf, ?_⟩, ?_, hbwOut, rfl, ?_⟩
    · show b1.len + 0 ≤ b1.cap
      omega
    · refine ⟨?_, ?_⟩
      · show bs.length = b1.len + 0
        rw [show bs.length = c.used from hbytes.1, ← hlen_sync, ← hlen]
        omega
      · intro k hk
        rw [show (⟨b1, 0⟩ : CursorState).used = b1.len + 0 from rfl] at hk
        have hk' : k < (syncM m c).2.buf.len := by
          rw [← hlen]
          omega
        have hk'' : k < c.used := by omega
        refine ⟨?_, ?_⟩
        · rw [hprefix k hk']
          simpa [syncM] using (hbytes.2 k hk'').1
        · exact hprefixInit k hk'
    · show want ≤ b1.cap - (b1.len + 0)
      omega
  · rw [if_neg hlt] at h
    cases h
    refine ⟨hwf, hc1wf, hbytes1, hbw1, rfl, ?_⟩
    show want ≤ (syncM m c).2.buf.cap - ((syncM m c).2.buf.len + 0)
    omega

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound` through `refill_spec`; not `EnsureFrame.total`. -/
theorem refill_room
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {want : Nat} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + want < 2 ^ 64)
    (h : refillM ensure m c want = some (m', c')) : want ≤ c'.room :=
  (refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed h).2.2.2.2.2

/-! ## Capacity and length of the write helpers -/

theorem setByte_cap {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    {m' : Mem} {b' : BufferState} (h : setByte m b k x = some (m', b')) :
    b'.cap = b.cap := by
  cases hb : b.heap with
  | none =>
      have h1 : setByte m b k x =
          some (m, { b with storage := fun j => if j = k then x else b.storage j }) := by
        simp [setByte, hb]
      rw [h1] at h
      cases h
      rfl
  | some p =>
      simp only [setByte, hb] at h
      cases hs : p.store? m k x.toNat with
      | error e =>
          simp only [hs] at h
          cases h
      | ok m2 =>
          simp only [hs] at h
          cases h
          rfl

theorem setBytes_cap {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    {m' : Mem} {b' : BufferState} (h : setBytes m b k bs = some (m', b')) :
    b'.cap = b.cap := by
  induction bs generalizing m b k with
  | nil => cases h; rfl
  | cons x xs ih =>
      cases hs : setByte m b k x with
      | none =>
          have h1 : setBytes m b k (x :: xs) = none := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          cases h
      | some r =>
          obtain ⟨m1, b1⟩ := r
          have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          rw [ih h, setByte_cap hs]

/-- A single buffer byte write keeps the recorded length. -/
theorem setByte_len {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    {m' : Mem} {b' : BufferState} (h : setByte m b k x = some (m', b')) :
    b'.len = b.len := by
  cases hb : b.heap with
  | none =>
      have h1 : setByte m b k x =
          some (m, { b with storage := fun j => if j = k then x else b.storage j }) := by
        simp [setByte, hb]
      rw [h1] at h
      cases h
      rfl
  | some p =>
      simp only [setByte, hb] at h
      cases hs : p.store? m k x.toNat with
      | error e =>
          simp only [hs] at h
          cases h
      | ok m2 =>
          simp only [hs] at h
          cases h
          rfl

theorem setBytes_len {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    {m' : Mem} {b' : BufferState} (h : setBytes m b k bs = some (m', b')) :
    b'.len = b.len := by
  induction bs generalizing m b k with
  | nil => cases h; rfl
  | cons x xs ih =>
      cases hs : setByte m b k x with
      | none =>
          have h1 : setBytes m b k (x :: xs) = none := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          cases h
      | some r =>
          obtain ⟨m1, b1⟩ := r
          have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
            simp [setBytes, setBytesFrom, hs]
          rw [h1] at h
          have hlen := setByte_len hs
          rw [ih h, hlen]


/-! ## One-step write lemmas -/

theorem putByteStep {m1 : Mem} {c1 c : CursorState} {x : UInt8} {bs : List UInt8}
    {m2 : Mem} {b2 : BufferState}
    (hwf1 : m1.WF) (hwell1 : BufferWellFormed m1 c1.buf)
    (hbytes1 : CursorBytes m1 c1 bs) (hfit1 : c1.used ≤ c1.buf.cap)
    (hbw1 : BufferHeapWritable c1.buf) (hused1 : c1.used = c.used)
    (hk : c1.used < c1.buf.cap)
    (hstep : setByte m1 c1.buf c1.used x = some (m2, b2)) :
    m2.WF ∧ CursorWellFormed m2 { buf := b2, pending := c1.pending + 1 } ∧
      CursorBytes m2 { buf := b2, pending := c1.pending + 1 } (bs ++ [x]) ∧
      BufferHeapWritable b2 ∧
      (CursorState.used { buf := b2, pending := c1.pending + 1 } : Nat) = c.used + 1 := by
  have hspec := setByte_spec hwf1 hwell1 (bufferHeapWidth_of_writable hbw1) hk hstep
  obtain ⟨hwf2, hlen2, hcap2, hheap2, howner2, hstor2, hwell2, hbyte2, hinit2, houtB2,
    hnone2⟩ := hspec
  have hw2 : BufferHeapWritable b2 := fun p hp => hbw1 p (by rw [← hheap2]; exact hp)
  refine ⟨hwf2, ⟨hwell2, ?_⟩, ?_, hw2, ?_⟩
  · simp only [CursorState.used]
    have hk' := hk
    simp only [CursorState.used] at hk'
    omega
  · refine cursorBytes_append (m := m1) (c := c1) (b' := b2) (bs := bs) (s := [x])
      hbytes1 hfit1 hlen2 hcap2 ?_ ?_ ?_
    · intro i hi
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      simpa using ⟨hbyte2, hinit2⟩
    · intro j hj hout
      refine houtB2 j hj ?_
      intro he
      exact hout 0 (by simp) (by simpa using he)
    · intro j hj hout hbi
      refine setBytes_init_frame (k := c1.used) (bs := [x]) (j := j)
        (bufferHeapWidth_of_writable hbw1) ?_ ?_ hbi
      · show setBytes m1 c1.buf c1.used [x] = some (m2, b2)
        unfold setBytes setBytesFrom
        rw [hstep]
        rfl
      · intro i hi
        exact hout i (by simpa using hi)
  · simp only [CursorState.used] at hused1 ⊢
    omega

theorem setBytesStep {m1 : Mem} {c1 c : CursorState} {s : List UInt8} {bs : List UInt8}
    {m2 : Mem} {b2 : BufferState}
    (hwf1 : m1.WF) (hwell1 : BufferWellFormed m1 c1.buf)
    (hbytes1 : CursorBytes m1 c1 bs) (hfit1 : c1.used ≤ c1.buf.cap)
    (hbw1 : BufferHeapWritable c1.buf) (hused1 : c1.used = c.used)
    (hk : ∀ i, i < s.length → c1.used + i < c1.buf.cap)
    (hstep : setBytes m1 c1.buf c1.used s = some (m2, b2)) :
    m2.WF ∧ CursorWellFormed m2 { buf := b2, pending := c1.pending + s.length } ∧
      CursorBytes m2 { buf := b2, pending := c1.pending + s.length } (bs ++ s) ∧
      BufferHeapWritable b2 ∧
      (CursorState.used { buf := b2, pending := c1.pending + s.length } : Nat) =
        c.used + s.length := by
  have hspec := setBytes_spec hwf1 hwell1 (bufferHeapWidth_of_writable hbw1) hk hstep
  obtain ⟨hwf2, hlen2, hcap2, hheap2, hwell2, hbyte2, houtB2, hnone2⟩ := hspec
  have hw2 : BufferHeapWritable b2 := fun p hp => hbw1 p (by rw [← hheap2]; exact hp)
  refine ⟨hwf2, ⟨hwell2, ?_⟩, ?_, hw2, ?_⟩
  · simp only [CursorState.used]
    have hk' := hk
    simp only [CursorState.used] at hk'
    have hfit1' := hfit1
    simp only [CursorState.used] at hfit1'
    rcases Nat.eq_zero_or_pos s.length with h0 | hpos
    · omega
    · have := hk' (s.length - 1) (by omega)
      omega
  · exact cursorBytes_append hbytes1 hfit1 hlen2 hcap2 hbyte2 houtB2
      (fun j hj hout hbi => setBytes_init_frame (bufferHeapWidth_of_writable hbw1) hstep hout hbi)
  · simp only [CursorState.used] at hused1 ⊢
    omega

/-! ## `putByte` -/

/-- `if (p == end) refill(16); p[0] = b; p += 1`. -/
def putByteM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (x : UInt8) : Option (Mem × CursorState) :=
  (if c.used = c.buf.cap then refillM ensure m c 16 else some (m, c)) >>= fun p1 =>
    (setByte p1.1 p1.2.buf p1.2.used x) >>= fun p2 =>
      some (p2.1, { buf := p2.2, pending := p1.2.pending + 1 })

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound` through `refill_spec` when the head is at the end. -/
theorem putByte_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {x : UInt8} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + 16 < 2 ^ 64)
    (h : putByteM ensure m c x = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ [x]) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + 1 := by
  unfold putByteM at h
  obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m1, c1⟩ := r1
  obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := r2
  cases hfin
  by_cases hfull : c.used = c.buf.cap
  · rw [if_pos hfull] at hr1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr1
    have hused1 : c1.used = c.used := h3.1.symm.trans hbytes.1
    have hk : c1.used < c1.buf.cap := by
      simp only [CursorState.room] at h6
      have := h2.fits
      omega
    exact putByteStep h1 h2.buffer h3 h2.fits h4 hused1 hk hr2
  · rw [if_neg hfull] at hr1
    cases hr1
    have hk : c.used < c.buf.cap := by
      have := hc.fits
      omega
    exact putByteStep hwf hc.buffer hbytes hc.fits hbw rfl hk hr2

/-! ## `appendBytes` -/

/-- `if (s.len == 0) return; if (s.len > room) refill(s.len); copy; p += s.len`. -/
def appendBytesM (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (s : List UInt8) : Option (Mem × CursorState) :=
  if s.length = 0 then some (m, c)
  else
    (if s.length > c.room then refillM ensure m c s.length else some (m, c)) >>= fun p1 =>
      (setBytes p1.1 p1.2.buf p1.2.used s) >>= fun p2 =>
        some (p2.1, { buf := p2.2, pending := p1.2.pending + s.length })

/-- Consumes `EnsureFrame.wf`, `EnsureFrame.writable` and
`EnsureFrame.capBound` through `refill_spec` on the growth branch only. -/
theorem appendBytes_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {s : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + s.length < 2 ^ 64)
    (h : appendBytesM ensure m c s = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ s) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + s.length := by
  unfold appendBytesM at h
  by_cases hnil : s.length = 0
  · rw [if_pos hnil] at h
    cases h
    refine ⟨hwf, hc, ?_, hbw, ?_⟩
    · have hs : s = [] := List.eq_nil_of_length_eq_zero hnil
      rw [hs, List.append_nil]
      exact hbytes
    · simp only [CursorState.used]
      omega
  · rw [if_neg hnil] at h
    obtain ⟨r1, hr1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m1, c1⟩ := r1
    obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m2, b2⟩ := r2
    cases hfin
    by_cases hbig : s.length > c.room
    · rw [if_pos hbig] at hr1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr1
      have hused1 : c1.used = c.used := h3.1.symm.trans hbytes.1
      have hk : ∀ i, i < s.length → c1.used + i < c1.buf.cap :=
        fun i hi => used_add_lt_cap h2.fits h6 hi
      exact setBytesStep h1 h2.buffer h3 h2.fits h4 hused1 hk hr2
    · rw [if_neg hbig] at hr1
      cases hr1
      have hroom : s.length ≤ c.room := by omega
      have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
        fun i hi => used_add_lt_cap hc.fits hroom hi
      exact setBytesStep hwf hc.buffer hbytes hc.fits hbw rfl hk hr2

/-! ## `putUnchecked` and the reserved scalar spellings -/

def putUncheckedM (m : Mem) (c : CursorState) (s : List UInt8) : Option (Mem × CursorState) :=
  (setBytes m c.buf c.used s) >>= fun r =>
    some (r.1, { buf := r.2, pending := c.pending + s.length })

def boolSpelling (value : Bool) : List UInt8 :=
  if value then [0x74, 0x72, 0x75, 0x65] else [0x66, 0x61, 0x6C, 0x73, 0x65]

def nullSpelling : List UInt8 := [0x6E, 0x75, 0x6C, 0x6C]

theorem boolSpelling_word :
    littleWord (boolSpelling true ++ List.replicate 4 0) = 0x0000000065757274 ∧
    littleWord (boolSpelling false ++ List.replicate 3 0) = 0x00000065736C6166 := by
  decide

theorem putUnchecked_spec {m : Mem} {c : CursorState} {s : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hroom : s.length ≤ c.room)
    (h : putUncheckedM m c s = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ s) ∧
      BufferHeapWritable c'.buf ∧ c'.buf.cap = c.buf.cap := by
  unfold putUncheckedM at h
  obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := r2
  cases hfin
  have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
    fun i hi => used_add_lt_cap hc.fits hroom hi
  have hstep := setBytesStep hwf hc.buffer hbytes hc.fits hbw rfl hk hr2
  exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, setBytes_cap hr2⟩

/-! ## `putIntUnchecked` dispatch -/

/-- The source's `scalar_room` (`python/src/zigolean_dumps.zig:222`): the room
every scalar writer assumes has already been reserved. -/
def scalarRoom : Nat := 64

/-- The source's `max_u32` (`python/src/zigolean_dumps.zig:458`): the largest
magnitude the 32-bit writer receives under `@intCast`. -/
def maxU32 : Nat := 0xFFFF_FFFF

theorem maxU32_eq : maxU32 = 2 ^ 32 - 1 := by decide

theorem two_pow_32_eq : (2 : Nat) ^ 32 = 4294967296 := by decide

/-- The source branch condition `magnitude <= max_u32` is exactly the
representability condition `magnitude < 2 ^ 32` of the `@intCast` to `u32`. -/
theorem putIntUnchecked_branch_true_iff (magnitude : Nat) :
    (magnitude ≤ maxU32) ↔ magnitude < 2 ^ 32 := by
  rw [maxU32_eq, two_pow_32_eq]
  omega

/-- The source `scalar_room` covers the signed decimal spelling of every
`u64` magnitude, so both writers fit the reserved scalar span. -/
theorem intSpelling_length_le_scalarRoom {negative : Bool} {magnitude : Nat}
    (hmag : magnitude < 2 ^ 64) :
    (intSpelling negative magnitude).length ≤ scalarRoom := by
  have hpow : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
  have hlt : magnitude < 10 ^ 20 := by omega
  have hlen : (decSpelling magnitude).length ≤ 20 :=
    decSpelling_length_le_of_lt (k := 20) (by decide) hlt
  rw [intSpelling_length]
  unfold scalarRoom
  cases negative <;> simp <;> omega

/-- The branch-selected integer writer over an M1 byte span: `writeDigits32`
when `magnitude ≤ max_u32`, otherwise `writeDigits` with the source's digit
count. -/
def putIntUncheckedRawM (m : Mem) (p : Ptr) (off : Nat) (negative : Bool)
    (magnitude : Nat) : Option (Nat × Mem) :=
  if magnitude ≤ maxU32 then
    writeDigits32M m p off negative magnitude
  else
    writeDigitsM m p off negative magnitude (decimalDigitCountSrc magnitude)

/-- Under a writable 21-byte span, the dispatch succeeds and the chosen writer
returns the signed spelling's length. -/
theorem putIntUncheckedRaw_some {m : Mem} {p : Ptr} {off : Nat}
    {negative : Bool} {magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 64)
    (hw : ∀ k, k < 21 → p.Writable m (off + k)) :
    ∃ m', putIntUncheckedRawM m p off negative magnitude =
      some ((intSpelling negative magnitude).length, m') := by
  unfold putIntUncheckedRawM
  by_cases hle : magnitude ≤ maxU32
  · rw [if_pos hle]
    have hlt : magnitude < 2 ^ 32 :=
      (putIntUnchecked_branch_true_iff magnitude).mp hle
    exact writeDigits32M_some hpw hlt (fun k hk => hw k (by omega))
  · rw [if_neg hle]
    have hge : 100000000 ≤ magnitude := by
      rw [maxU32_eq] at hle
      omega
    exact writeDigitsM_large_some hpw hmag hge (fun k hk => hw k (by omega))

/-- Both dispatch branches write the same `intSpelling` bytes: the low branch
is the 32-bit writer under its `magnitude < 2 ^ 32` domain, and the high branch
is the 64-bit writer with the source digit count. -/
theorem putIntUncheckedRaw_spec {m m' : Mem} {p : Ptr} {off : Nat}
    {negative : Bool} {magnitude : Nat}
    (hpw : p.width = 1) (hmag : magnitude < 2 ^ 64)
    (hw : ∀ k, k < 21 → p.Writable m (off + k))
    (h : putIntUncheckedRawM m p off negative magnitude =
      some ((intSpelling negative magnitude).length, m')) :
    ObservedFrom m' p off (intSpelling negative magnitude).length
      (intSpelling negative magnitude) := by
  unfold putIntUncheckedRawM at h
  by_cases hle : magnitude ≤ maxU32
  · rw [if_pos hle] at h
    have hlt : magnitude < 2 ^ 32 :=
      (putIntUnchecked_branch_true_iff magnitude).mp hle
    exact writeDigits32_spec hpw hlt (fun k hk => hw k (by omega)) h
  · rw [if_neg hle] at h
    exact writeDigits_with_digitCount_closed hpw hmag (fun k hk => hw k (by omega)) h

/-- The cursor-level model of `putIntUnchecked`: the unchecked write of the
signed spelling into the reserved cursor span. -/
def putIntUncheckedM (m : Mem) (c : CursorState) (negative : Bool)
    (magnitude : Nat) : Option (Mem × CursorState) :=
  putUncheckedM m c (intSpelling negative magnitude)

/-- The written spelling is observed on the cursor's heap span in the cursor
result memory itself. -/
theorem putIntUnchecked_observed
    {m : Mem} {c : CursorState} {negative : Bool} {magnitude : Nat}
    {bs : List UInt8} {m' : Mem} {c' : CursorState} {p : Ptr}
    (hh : c.buf.heap = some p)
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hmag : magnitude < 2 ^ 64)
    (hroom : scalarRoom ≤ c.room)
    (h : putIntUncheckedM m c negative magnitude = some (m', c')) :
    ObservedFrom m' p c.used (intSpelling negative magnitude).length
      (intSpelling negative magnitude) := by
  have hlen : (intSpelling negative magnitude).length ≤ c.room :=
    Nat.le_trans (intSpelling_length_le_scalarRoom hmag) hroom
  have hk : ∀ i, i < (intSpelling negative magnitude).length →
      c.used + i < c.buf.cap := by
    intro i hi
    simp only [CursorState.room] at hlen
    omega
  unfold putIntUncheckedM putUncheckedM at h
  obtain ⟨r2, hr2, hfin⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m2, b2⟩ := r2
  cases hfin
  obtain ⟨-, -, -, hb2heap, -, hbytes2, -, -, -⟩ :=
    setBytes_spec hwf hc.buffer (bufferHeapWidth_of_writable hbw) hk hr2
  have hb2p : b2.heap = some p := by rw [hb2heap, hh]
  have hpos : 0 < (intSpelling negative magnitude).length := by
    have hne := intSpelling_nonempty negative magnitude
    exact List.length_pos_iff.mpr hne
  have h0init : BufferInit m2 b2 c.used := by
    have h0 := (hbytes2 0 hpos).2
    simpa using h0
  unfold BufferInit at h0init
  rw [hb2p] at h0init
  obtain ⟨cell, hcell, hgen, _⟩ := h0init
  refine ⟨Nat.le_refl _, cell, hcell, hgen, ?_⟩
  intro k hklen
  have hb := hbytes2 k hklen
  have hbyte := hb.1
  unfold BufferByte at hbyte
  rw [hb2p] at hbyte
  simp only [hcell, hgen, if_pos] at hbyte
  have hinitk := hb.2
  unfold BufferInit at hinitk
  rw [hb2p] at hinitk
  obtain ⟨cellk, hcellk, hgenk, hinitk'⟩ := hinitk
  have hceq : cellk = cell := Option.some.inj (hcellk.symm.trans hcell)
  rw [hceq] at hgenk hinitk'
  refine ⟨?_, ?_⟩
  · simpa [Nat.add_assoc] using hbyte
  · simpa [Nat.add_assoc] using hinitk'

/-- `putIntUnchecked` inherits the unchecked-write postcondition under the
source's `scalar_room` reservation and the explicit `u64` magnitude domain. -/
theorem putIntUnchecked_spec {m : Mem} {c : CursorState} {negative : Bool}
    {magnitude : Nat} {bs : List UInt8} {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hmag : magnitude < 2 ^ 64)
    (hroom : scalarRoom ≤ c.room)
    (h : putIntUncheckedM m c negative magnitude = some (m', c')) :
    m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ intSpelling negative magnitude) ∧
      BufferHeapWritable c'.buf ∧ c'.buf.cap = c.buf.cap := by
  have hlen : (intSpelling negative magnitude).length ≤ c.room :=
    Nat.le_trans (intSpelling_length_le_scalarRoom hmag) hroom
  have h' : putUncheckedM m c (intSpelling negative magnitude) = some (m', c') := by
    simpa only [putIntUncheckedM] using h
  exact putUnchecked_spec hwf hc hbytes hbw hlen h'

/-- The cursor result and any raw dispatch run observe the same spelling bytes
at the cursor's heap span: the cursor memory itself satisfies the raw-dispatch
observed-bytes predicate, and every raw dispatch run on the same span satisfies
the same predicate. -/
theorem putIntUnchecked_dispatch_spec
    {m : Mem} {c : CursorState} {negative : Bool} {magnitude : Nat}
    {bs : List UInt8} {m' : Mem} {c' : CursorState} {p : Ptr}
    (hh : c.buf.heap = some p) (hpw : p.width = 1)
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hmag : magnitude < 2 ^ 64)
    (hroom : scalarRoom ≤ c.room)
    (hw : ∀ k, k < 21 → p.Writable m (c.used + k))
    (h : putIntUncheckedM m c negative magnitude = some (m', c')) :
    (m'.WF ∧ CursorWellFormed m' c' ∧
      CursorBytes m' c' (bs ++ intSpelling negative magnitude) ∧
      BufferHeapWritable c'.buf ∧ c'.buf.cap = c.buf.cap) ∧
    ObservedFrom m' p c.used (intSpelling negative magnitude).length
      (intSpelling negative magnitude) ∧
    (∀ mraw, putIntUncheckedRawM m p c.used negative magnitude =
        some ((intSpelling negative magnitude).length, mraw) →
      ObservedFrom mraw p c.used (intSpelling negative magnitude).length
        (intSpelling negative magnitude)) := by
  refine ⟨putIntUnchecked_spec hwf hc hbytes hbw hmag hroom h,
    putIntUnchecked_observed hh hwf hc hbytes hbw hmag hroom h, ?_⟩
  intro mraw hmraw
  exact putIntUncheckedRaw_spec hpw hmag hw hmraw

/-- The dispatch boundary is exact: `max_u32` takes the 32-bit branch and
`max_u32 + 1` takes the 64-bit branch. -/
theorem witness_putIntUnchecked_boundary :
    decide (0 ≤ maxU32) = true ∧
      decide (4294967295 ≤ maxU32) = true ∧
      decide (4294967296 ≤ maxU32) = false := by
  decide

/-- Successful raw writes on both dispatch branches at the concrete witness
memory and pointer, with the low branch at `42` and the high branch at
`2 ^ 32`. -/
theorem witness_putIntUncheckedRaw_low :
    ∃ m' : Mem, putIntUncheckedRawM witnessMem witnessPtr 0 false 42 =
      some ((intSpelling false 42).length, m') :=
  putIntUncheckedRaw_some witnessPtr_width (by decide)
    (fun k hk => witnessPtr_writable (by omega))

theorem witness_putIntUncheckedRaw_high :
    ∃ m' : Mem,
      putIntUncheckedRawM witnessMem witnessPtr 0 false 4294967296 =
        some ((intSpelling false 4294967296).length, m') :=
  putIntUncheckedRaw_some witnessPtr_width (by decide)
    (fun k hk => witnessPtr_writable (by omega))

theorem witness_putIntUncheckedRaw_low_obs :
    ∃ m' : Mem,
      putIntUncheckedRawM witnessMem witnessPtr 0 false 42 =
          some ((intSpelling false 42).length, m') ∧
        ObservedFrom m' witnessPtr 0 (intSpelling false 42).length
          (intSpelling false 42) := by
  obtain ⟨m', hm'⟩ := witness_putIntUncheckedRaw_low
  exact ⟨m', hm',
    putIntUncheckedRaw_spec witnessPtr_width (by decide)
      (fun k hk => witnessPtr_writable (by omega)) hm'⟩

theorem witness_putIntUncheckedRaw_high_obs :
    ∃ m' : Mem,
      putIntUncheckedRawM witnessMem witnessPtr 0 false 4294967296 =
          some ((intSpelling false 4294967296).length, m') ∧
        ObservedFrom m' witnessPtr 0 (intSpelling false 4294967296).length
          (intSpelling false 4294967296) := by
  obtain ⟨m', hm'⟩ := witness_putIntUncheckedRaw_high
  exact ⟨m', hm',
    putIntUncheckedRaw_spec witnessPtr_width (by decide)
      (fun k hk => witnessPtr_writable (by omega)) hm'⟩

/-- The shared model spelling at a concrete magnitude in each sign. -/
theorem witness_putIntUnchecked_spelling :
    intSpelling false 42 = [0x34, 0x32] ∧
      intSpelling true 42 = [0x2D, 0x34, 0x32] := by
  constructor
  · unfold intSpelling
    simp only [Bool.false_eq_true, ite_false, List.nil_append]
    exact witness_decSpelling_42
  · unfold intSpelling
    simp only [ite_true, List.singleton_append]
    rw [witness_decSpelling_42]

/-! ## Success of the writers -/

theorem setByte_some {m : Mem} {b : BufferState} {k : Nat} {x : UInt8}
    (hb : BufferWellFormed m b) (hbw : BufferHeapWritable b) (hk : k < b.cap) :
    ∃ m' b', setByte m b k x = some (m', b') := by
  cases hp : b.heap with
  | none =>
      exact ⟨m, { b with storage := fun j => if j = k then x else b.storage j },
        by simp [setByte, hp]⟩
  | some p =>
      obtain ⟨hwid, hnc⟩ := hbw p hp
      obtain ⟨c, hc, hgen⟩ := hb.heapLive p hp
      have hoff := hb.heapOffset p hp
      have hext := hb.heapExtent p c hp hc hgen
      have hbnd : p.offset + k * p.width + p.width ≤ c.extent := by
        rw [hwid, hoff]
        omega
      obtain ⟨m', hstore⟩ := Ptr.writable_store (i := k) (v := x.toNat)
        ⟨hnc, c, hc, hgen, hbnd⟩
      exact ⟨m', b, by simp [setByte, hp, hstore]⟩

theorem setBytes_some {m : Mem} {b : BufferState} {k : Nat} {bs : List UInt8}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWritable b)
    (hk : ∀ i, i < bs.length → k + i < b.cap) :
    ∃ m' b', setBytes m b k bs = some (m', b') := by
  induction bs generalizing m b k with
  | nil => exact ⟨m, b, by simp [setBytes, setBytesFrom]⟩
  | cons x xs ih =>
      have hk0 : k + 0 < b.cap := hk 0 (by simp)
      obtain ⟨m1, b1, hs⟩ := setByte_some (x := x) (k := k) hb hbw hk0
      have hspec := setByte_spec hwf hb (bufferHeapWidth_of_writable hbw) hk0 hs
      obtain ⟨hwf1, hlen1, hcap1, hheap1, howner1, hstor1, hwell1, hbyte1, hinit1,
        houtB1, hnone1⟩ := hspec
      have hbw1 : BufferHeapWritable b1 := by
        intro p hp
        exact hbw p (by rw [← hheap1]; exact hp)
      have hk' : ∀ i, i < xs.length → (k + 1) + i < b1.cap := by
        intro i hi
        have := hk (i + 1) (by simp [hi])
        omega
      obtain ⟨m2, b2, hs2⟩ := ih hwf1 hwell1 hbw1 hk'
      refine ⟨m2, b2, ?_⟩
      have h1 : setBytes m b k (x :: xs) = setBytes m1 b1 (k + 1) xs := by
        simp [setBytes, setBytesFrom, hs]
      rw [h1]
      exact hs2

theorem refillM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {want : Nat} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + want < 2 ^ 64) :
    ∃ m' c', refillM ensure m c want = some (m', c') := by
  unfold refillM
  by_cases hlt : (syncM m c).2.buf.cap - (syncM m c).2.buf.len < want
  · rw [if_pos hlt]
    have hwf_sync : BufferWellFormed m (syncM m c).2.buf := syncM_wellFormed hc hbytes
    have hneed' : (syncM m c).2.buf.len + want < 2 ^ 64 := by
      rw [show (syncM m c).2.buf.len = c.used from rfl]
      exact hneed
    obtain ⟨r, hr⟩ := hFrame.total m (syncM m c).2.buf want hwf hwf_sync hneed'
    exact ⟨r.1, { buf := r.2, pending := 0 }, by
      rw [hr]
      rfl⟩
  · rw [if_neg hlt]
    exact ⟨m, (syncM m c).2, rfl⟩

/-- Consumes all four facts through `refillM_some` (`total`) and
`refill_spec` (`wf`, `writable`, `capBound`). -/
theorem appendBytesM_some
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    {m : Mem} {c : CursorState} {s : List UInt8} {bs : List UInt8}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + s.length < 2 ^ 64) :
    ∃ r, appendBytesM ensure m c s = some r := by
  unfold appendBytesM
  by_cases hnil : s.length = 0
  · rw [if_pos hnil]
    exact ⟨(m, c), rfl⟩
  · rw [if_neg hnil]
    by_cases hbig : s.length > c.room
    · rw [if_pos hbig]
      obtain ⟨m1, c1, hr⟩ := refillM_some ensure hFrame hwf hc hbytes hbw hneed
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        refill_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr
      have hk : ∀ i, i < s.length → c1.used + i < c1.buf.cap :=
        fun i hi => used_add_lt_cap h2.fits h6 hi
      obtain ⟨m2, b2, hs⟩ := setBytes_some h1 h2.buffer h4 hk
      refine ⟨(m2, { buf := b2, pending := c1.pending + s.length }), ?_⟩
      simp [hr, hs]
    · rw [if_neg hbig]
      have hroom : s.length ≤ c.room := by omega
      have hk : ∀ i, i < s.length → c.used + i < c.buf.cap :=
        fun i hi => used_add_lt_cap hc.fits hroom hi
      obtain ⟨m2, b2, hs⟩ := setBytes_some hwf hc.buffer hbw hk
      refine ⟨(m2, { buf := b2, pending := c.pending + s.length }), ?_⟩
      simp [hs]

/-! ## The `Refines` instance -/

def appendBytesProc (ensure : Mem → BufferState → Nat → Option (Mem × BufferState)) :
    SourceProc (CursorState × List UInt8 × List UInt8) (CursorState × List UInt8) where
  sourceText := appendBytesSourceText
  sourceSha256 := appendBytesSha256
  pre := fun m x =>
    CursorWellFormed m x.1 ∧ CursorBytes m x.1 x.2.1 ∧
      x.2.2.length ≤ x.1.room ∧ BufferHeapWritable x.1.buf ∧
      x.1.used + x.2.2.length < 2 ^ 64
  run := fun m x =>
    match appendBytesM ensure m x.1 x.2.2 with
    | some (m', c') => .ok (c', x.2.1 ++ x.2.2) m'
    | none => .error .noMemory m

/-- Consumes all four facts through `appendBytesM_some` (`total`) and
`appendBytes_spec` (`wf`, `writable`, `capBound`). -/
theorem appendBytes_refines_pinned
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure) :
    RefinesWithPin (appendBytesProc ensure) appendBytesSourceText appendBytesSha256
      (fun x => .ok (x.2.1 ++ x.2.2))
      (fun y m' d => y.2 = d ∧ CursorBytes m' y.1 d)
      (fun _m x y _m' => y.2 = x.2.1 ++ x.2.2) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro m x hm hpre y m' hrun
    obtain ⟨hc, hbytes, hroom, hbw, hneed⟩ := hpre
    obtain ⟨r, hr⟩ := appendBytesM_some ensure hEnsure hFrame hm hc hbytes hbw hneed
    obtain ⟨m0, c0⟩ := r
    simp only [appendBytesProc, hr] at hrun
    cases hrun
    have hspec := appendBytes_spec ensure hm hc hbytes hEnsure hFrame hbw hneed hr
    exact ⟨x.2.1 ++ x.2.2, rfl, ⟨rfl, hspec.2.2.1⟩, hspec.1, rfl⟩
  · intro m x hm hpre e m' herr
    obtain ⟨hc, hbytes, hroom, hbw, hneed⟩ := hpre
    obtain ⟨r, hr⟩ := appendBytesM_some ensure hEnsure hFrame hm hc hbytes hbw hneed
    obtain ⟨m0, c0⟩ := r
    simp only [appendBytesProc, hr] at herr
    cases herr
  · intro m x hm hpre f m' hfault
    obtain ⟨hc, hbytes, hroom, hbw, hneed⟩ := hpre
    obtain ⟨r, hr⟩ := appendBytesM_some ensure hEnsure hFrame hm hc hbytes hbw hneed
    obtain ⟨m0, c0⟩ := r
    simp only [appendBytesProc, hr] at hfault
    cases hfault

/-! ## Non-vacuity witnesses -/

def witnessBuffer : BufferState := ⟨fun _ => 0, none, none, 0, 512⟩

theorem witnessBuffer_wellFormed : BufferWellFormed Mem.empty witnessBuffer where
  lenLeCap := by decide
  inlineCap := by decide
  heapLive := by intro p hp; cases hp
  heapOffset := by intro p hp; cases hp
  heapExtent := by intro p c hp; cases hp
  heapPrefixInitialized := by intro p c hp; cases hp

theorem witness_cursor_empty :
    CursorWellFormed Mem.empty ⟨witnessBuffer, 0⟩ ∧
      CursorBytes Mem.empty ⟨witnessBuffer, 0⟩ [] ∧
      (⟨witnessBuffer, 0⟩ : CursorState).room = 512 := by
  refine ⟨⟨witnessBuffer_wellFormed, by decide⟩, ⟨by decide, ?_⟩, by decide⟩
  intro k hk
  exact absurd hk (Nat.not_lt_zero k)

theorem witness_cursor_room_zero :
    (⟨witnessBuffer, 0⟩ : CursorState).room = 0 ↔
      (⟨witnessBuffer, 0⟩ : CursorState).used =
        (⟨witnessBuffer, 0⟩ : CursorState).buf.cap :=
  cursor_room_zero_iff (by decide)

#print axioms ensureClamp
#print axioms witness_ensureFrame
#print axioms bufferByte_update_len
#print axioms bufferInit_update_len
#print axioms bufferWellFormed_sync
#print axioms getD_append_left
#print axioms getD_append_right
#print axioms setByte_frame
#print axioms setBytes_init_frame
#print axioms syncM_buf
#print axioms syncM_pending
#print axioms syncM_used
#print axioms cursorBytes_congr
#print axioms cursorWellFormed_congr
#print axioms cursorBytes_append
#print axioms used_add_lt_cap
#print axioms sync_spec
#print axioms reacquire_spec
#print axioms cursor_room_zero_iff
#print axioms syncM_wellFormed
#print axioms refill_spec
#print axioms refill_room
#print axioms setByte_cap
#print axioms setBytes_cap
#print axioms setByte_len
#print axioms setBytes_len
#print axioms putByteStep
#print axioms setBytesStep
#print axioms putByte_spec
#print axioms appendBytes_spec
#print axioms boolSpelling_word
#print axioms putUnchecked_spec
#print axioms maxU32_eq
#print axioms two_pow_32_eq
#print axioms putIntUnchecked_branch_true_iff
#print axioms intSpelling_length_le_scalarRoom
#print axioms putIntUncheckedRaw_some
#print axioms putIntUncheckedRaw_spec
#print axioms putIntUnchecked_dispatch_spec
#print axioms putIntUnchecked_observed
#print axioms putIntUnchecked_spec
#print axioms witness_putIntUnchecked_boundary
#print axioms witness_putIntUncheckedRaw_low
#print axioms witness_putIntUncheckedRaw_high
#print axioms witness_putIntUncheckedRaw_low_obs
#print axioms witness_putIntUncheckedRaw_high_obs
#print axioms witness_putIntUnchecked_spelling
#print axioms setByte_some
#print axioms setBytes_some
#print axioms refillM_some
#print axioms appendBytesM_some
#print axioms appendBytes_refines_pinned
#print axioms witnessBuffer_wellFormed
#print axioms witness_cursor_empty
#print axioms witness_cursor_room_zero

end Zjson.Theory.ZigSubset.Encoder
