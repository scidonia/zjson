/-
Source-level denotations for the shipped encoder float table, `Encoder`
declaration, and the float source methods/wrappers
(`python/src/zigolean_dumps.zig`):

* `pow10_f64` (`:461-464`) is pinned as the exact sixteen-entry decimal table
  in source order, together with its IEEE-754 binary64 bit patterns.  The
  table data is modeled as data; the pinned `writeShortFloat`/`roundToInteger`
  control and byte models over abstract f64 observations are in
  `EncoderFloatSearchSource`.
* `Encoder` (`:1288-1294`) is pinned by its field declaration.  The default
  field initializers produce the committed `EncoderState` with a zero-length
  buffer, zero-depth guard, and D1's compact options; the `undefined` storage,
  guard, and encoder arrays are unconstrained source state.
* `Buffer.appendShortFloat` (`:90-95`), `Encoder.floatValue`
  (`:1402-1409`) and `Cursor.putFloat` (`:641-652`, pinned in
  `CursorSource`) are modeled over D1's supplied `FloatRenderers` and the
  committed buffer/cursor/ensure contracts (`EnsureFrame` and
  `BufferEnsureFullTarget`).  The pinned short-form control/byte models are in
  `EncoderFloatSearchSource`, while the concrete `std.fmt.float.render`
  scientific renderer, the concrete `roundToInteger` realization and the
  revised X3 lowering contract are established in `EncoderFloatRealization`,
  `EncoderFloatLowering` and `EncoderFloatSourceContract`; the old D1
  `ShortFormPolicy` is refuted at `leanFloatOps` by
  `not_shortFormPolicy_leanFloatOps`, and `FloatRendererSourceContract` is the
  corrected shipped contract.

All source slices are pinned by exact text and SHA-256 digest; the working
source pin is checked in `Encoder.Checks`.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderMethodsSource
import Zjson.Theory.ZigSubset.Encoder.EncoderTailSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open LeanLLVM.JSON
open ByteString
open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

/-- Exact text of `pow10_f64` (`python/src/zigolean_dumps.zig:461-464`),
sha256 `3c269c5e20ae42f01de4527feab37bfc992593bf7bee29dc4f223a80acb8f3e1`. -/
def pow10F64SourceText : String :=
  "const pow10_f64 = [16]f64{\n" ++
  "    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,\n" ++
  "    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,\n" ++
  "};\n"

def pow10F64Sha256 : String :=
  "3c269c5e20ae42f01de4527feab37bfc992593bf7bee29dc4f223a80acb8f3e1"

/-- Exact text of the `Encoder` field declaration
(`python/src/zigolean_dumps.zig:1288-1294`),
sha256 `da69a85559327e42969c51d605019d4c53c4e269ce49b956392828b55a73f2dc`. -/
def encoderDeclSourceText : String :=
  "pub const Encoder = struct {\n" ++
  "    buf: Buffer = .{},\n" ++
  "    guard: Guard = .{},\n" ++
  "    kinds: [max_depth]ContainerKind = undefined,\n" ++
  "    /// Whether the open container at the same depth has written an item.\n" ++
  "    has_items: [max_depth]bool = undefined,\n" ++
  "    opts: Options = .{},\n"

def encoderDeclSha256 : String :=
  "da69a85559327e42969c51d605019d4c53c4e269ce49b956392828b55a73f2dc"

/-- Exact text of the `Buffer` default field declarations
(`python/src/zigolean_dumps.zig:97-101`),
sha256 `dde5d67ab4d2f73a5f40dcedd8b191d330fb1288f6b8c945b393db34f7e9dacf`. -/
def bufferDefaultsSourceText : String :=
  "    storage: [inline_cap]u8 = undefined,\n" ++
  "    heap: ?[*]u8 = null,\n" ++
  "    owner: ?Owner = null,\n" ++
  "    len: usize = 0,\n" ++
  "    cap: usize = inline_cap,\n"

def bufferDefaultsSha256 : String :=
  "dde5d67ab4d2f73a5f40dcedd8b191d330fb1288f6b8c945b393db34f7e9dacf"

/-- Exact text of the `Guard` default field declarations
(`python/src/zigolean_dumps.zig:872-878`),
sha256 `60bc73d67bd3188bcf2be1885f636eb2b69dda030c3fc160852b3a35906602bd`. -/
def guardDefaultsSourceText : String :=
  "    ids: [max_depth]usize = undefined,\n" ++
  "    /// The bucket each open container hashed to (high bits) and the previous\n" ++
  "    /// stack index in that bucket (low bits), so a push stores one word and a\n" ++
  "    /// pop does not repeat the mix its push already did.\n" ++
  "    links: [max_depth]u32 = undefined,\n" ++
  "    heads: [bucket_count]u16 = undefined,\n" ++
  "    depth: usize = 0,\n"

def guardDefaultsSha256 : String :=
  "60bc73d67bd3188bcf2be1885f636eb2b69dda030c3fc160852b3a35906602bd"

/-- Exact text of `Buffer.appendShortFloat` (`python/src/zigolean_dumps.zig:90-95`),
sha256 `045ce09f6386e17178cff02141b938f39ebcbaa26aa51d601b4575810d140cd4`. -/
def appendShortFloatSourceText : String :=
  "    pub fn appendShortFloat(self: *Buffer, value: f64) EncodeError!bool {\n" ++
  "        try self.ensure(max_short_float);\n" ++
  "        const len = writeShortFloat(self.base() + self.len, value) orelse return false;\n" ++
  "        self.len += len;\n" ++
  "        return true;\n" ++
  "    }\n"

def appendShortFloatSha256 : String :=
  "045ce09f6386e17178cff02141b938f39ebcbaa26aa51d601b4575810d140cd4"

/-- Exact text of `Encoder.floatValue`
(`python/src/zigolean_dumps.zig:1402-1409`),
sha256 `9055456eef5625bc4117e6114c576d6748396c9d3865a05c925576bd71947102`. -/
def floatValueSourceText : String :=
  "    pub fn floatValue(self: *Encoder, value: f64) EncodeError!void {\n" ++
  "        if (!std.math.isFinite(value)) return error.NonFiniteFloat;\n" ++
  "        if (try self.buf.appendShortFloat(value)) return;\n" ++
  "        var tmp: [64]u8 = undefined;\n" ++
  "        const text = std.fmt.float.render(&tmp, value, .{ .mode = .scientific }) catch\n" ++
  "            return error.NoMemory;\n" ++
  "        try self.buf.appendSlice(text);\n" ++
  "    }\n"

def floatValueSha256 : String :=
  "9055456eef5625bc4117e6114c576d6748396c9d3865a05c925576bd71947102"

theorem encoderFloat_pin_shape :
    pow10F64Sha256.length = 64 ∧ encoderDeclSha256.length = 64 ∧
      bufferDefaultsSha256.length = 64 ∧ guardDefaultsSha256.length = 64 ∧
      appendShortFloatSha256.length = 64 ∧ floatValueSha256.length = 64 := by
  decide

/-! ## `pow10_f64` table -/

/-- The sixteen `f64` entries of `pow10_f64` in source order. -/
def pow10F64Source : List Float :=
  [1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7,
   1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15]

/-- The same sixteen values as their IEEE-754 binary64 bit patterns. -/
def pow10F64Bits : List UInt64 :=
  [0x3FF0000000000000, 0x4024000000000000, 0x4059000000000000, 0x408F400000000000,
   0x40C3880000000000, 0x40F86A0000000000, 0x412E848000000000, 0x416312D000000000,
   0x4197D78400000000, 0x41CDCD6500000000, 0x4202A05F20000000, 0x42374876E8000000,
   0x426D1A94A2000000, 0x42A2309CE5400000, 0x42D6BCC41E900000, 0x430C6BF526340000]

theorem pow10F64_source_denotation :
    pow10F64Source.length = 16 ∧
      pow10F64Bits.length = 16 ∧
      pow10F64Source = pow10F64Bits.map Float.ofBits ∧
      pow10F64Source =
        [1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7,
         1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15] := by
  decide

/-! ## `Encoder` declaration -/

/-- The source `Buffer{}` default from the pinned `Buffer` field declarations
(`:97-101`): unconstrained inline storage, no heap span, no owner, zero length,
and the inline capacity. -/
def bufferStateInit (storage : Nat → UInt8) : BufferState :=
  { storage := storage
    heap := none
    owner := none
    len := 0
    cap := bufferInlineCap }

/-- The source `Guard{}` default from the pinned `Guard` field declarations
(`:872-878`): unconstrained stack arrays and bucket heads, zero depth. -/
def guardStateInit (ids links : Nat → Nat) (heads : Nat → Option Nat) :
    GuardState :=
  { ids := ids
    links := links
    heads := heads
    depth := 0 }

/-- The source `Encoder` default field initializers with their `undefined`
arrays passed through unconstrained. -/
def encoderInitSource
    (storage : Nat → UInt8) (guardIds guardLinks : Nat → Nat)
    (guardHeads : Nat → Option Nat) (kinds : Nat → ContainerKind)
    (hasItems : Nat → Bool) : EncoderState :=
  { buf := bufferStateInit storage
    guard := guardStateInit guardIds guardLinks guardHeads
    kinds := kinds
    hasItems := hasItems
    opts := {} }

/-- The source default field initializers (`:1288-1294`), together with the
pinned `Buffer` and `Guard` default field declarations (`:97-101`, `:872-878`),
produce the receiver state with the fixed scalar defaults and every
`undefined` array unconstrained. -/
theorem encoderDecl_denotation
    (storage : Nat → UInt8) (guardIds guardLinks : Nat → Nat)
    (guardHeads : Nat → Option Nat) (kinds : Nat → ContainerKind)
    (hasItems : Nat → Bool) :
    (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).buf =
        bufferStateInit storage ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).buf.storage =
        storage ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).buf.len = 0 ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).buf.cap = 512 ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).buf.heap = none ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).buf.owner = none ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).guard =
        guardStateInit guardIds guardLinks guardHeads ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).guard.ids = guardIds ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).guard.links = guardLinks ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).guard.heads = guardHeads ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).guard.depth = 0 ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).kinds = kinds ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).hasItems = hasItems ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).opts =
        ({} : SourceOptions) ∧
      (encoderInitSource storage guardIds guardLinks guardHeads kinds hasItems).opts.toModel =
        Zjson.Python.Dumps.Options.compact := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `appendShortFloat` -/

/-- The source's `max_short_float` reserve. -/
def floatShortReserve : Nat := 32

/-- The source helper contract of `writeShortFloat`: its optional accepted text
fits the reserved span. -/
def ShortFormBound (r : FloatRenderers) : Prop :=
  ∀ f t, r.shortForm f = some t → t.length ≤ floatShortReserve

/-- The source `Buffer.appendShortFloat`: ensure the reserve, consult the
short-form search, then either leave the length unchanged or store its bytes. -/
def appendShortFloatM
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (r : FloatRenderers) (m : Mem) (b : BufferState) (value : Float) :
    Option (Bool × Mem × BufferState) :=
  match ensure m b floatShortReserve with
  | none => none
  | some (m1, b1) =>
      match r.shortForm value with
      | none => some (false, m1, b1)
      | some text =>
          match setBytes m1 b1 b1.len text.toList with
          | none => none
          | some (m2, b2) =>
              some (true, m2, { b2 with len := b1.len + text.toList.length })

/-- Buffer bytes after storing `text` at the end of the prefix and updating the
recorded length. -/
private theorem bufferBytes_after_store_append
    {m0 m1 m2 : Mem} {b0 b1 b2 b' : BufferState} {bs text : List UInt8}
    (hbytes : BufferBytes m0 b0 bs)
    (hlen1 : b1.len = b0.len)
    (hprefixB : ∀ k, k < b0.len → BufferByte m1 b1 k = BufferByte m0 b0 k)
    (hprefixI : ∀ k, k < b0.len → BufferInit m1 b1 k)
    (hm1wf : m1.WF) (hwell1 : BufferWellFormed m1 b1)
    (hwidth1 : BufferHeapWidth b1)
    (hk : ∀ i, i < text.length → b1.len + i < b1.cap)
    (hset : setBytes m1 b1 b1.len text = some (m2, b2))
    (hb' : b' = { b2 with len := b1.len + text.length }) :
    BufferBytes m2 b' (bs ++ text) ∧ b'.len = b0.len + text.length := by
  obtain ⟨hm2wf, hb2len, hb2cap, hb2heap, hb2wf, hstore, hframeB, hframeI, hmeq⟩ :=
    setBytes_spec hm1wf hwell1 hwidth1 hk hset
  have hbslen0 : b0.len = bs.length := hbytes.1
  have hblen : b1.len = bs.length := hlen1.trans hbslen0
  subst b'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.length_append]
    omega
  · intro k hk'
    change k < b1.len + text.length at hk'
    rcases Nat.lt_or_ge k b1.len with hlt | hge
    · have hkold : k < b0.len := by omega
      have hcapb1 : k < b1.cap := by
        have := hwell1.lenLeCap
        omega
      have hne : ∀ i, i < text.length → k ≠ b1.len + i := by omega
      have hout := hframeB k hcapb1 hne
      have hbi := hframeI k hcapb1 hne
      refine ⟨?_, ?_⟩
      · rw [bufferByte_update_len]
        rw [hout]
        rw [hprefixB k hkold, (hbytes.2 k hkold).1]
        have hkbs : k < bs.length := by omega
        exact (getD_append_left (a := bs) (b := text) hkbs).symm
      · rw [bufferInit_update_len]
        exact hbi.mpr (hprefixI k hkold)
    · let i := k - b1.len
      have hki : k = b1.len + i := by omega
      have hi : i < text.length := by omega
      have hst := hstore i hi
      refine ⟨?_, ?_⟩
      · rw [hki, bufferByte_update_len]
        rw [hst.1, hblen]
        exact (getD_append_right (a := bs) (b := text) (k := i)).symm
      · rw [hki, bufferInit_update_len]
        exact hst.2
  · dsimp only
    omega

theorem putFloat_pin_shape :
    putFloatSourceText.length > 0 ∧ putFloatSha256.length = 64 := by
  decide

theorem appendShortFloat_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (r : FloatRenderers)
    {m : Mem} {b : BufferState} {bs : List UInt8} {value : Float}
    {flag : Bool} {m' : Mem} {b' : BufferState}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWritable b)
    (hbytes : BufferBytes m b bs)
    (hneed : b.len + floatShortReserve < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hBound : ShortFormBound r)
    (h : appendShortFloatM ensure r m b value = some (flag, m', b')) :
    match flag with
    | true =>
        ∃ text : Bytes, r.shortForm value = some text ∧
          m'.WF ∧ BufferWellFormed m' b' ∧ BufferHeapWidth b' ∧
          BufferHeapWritable b' ∧ BufferBytes m' b' (bs ++ text.toList) ∧
          b'.len = b.len + text.toList.length
    | false =>
        r.shortForm value = none ∧
          m'.WF ∧ BufferWellFormed m' b' ∧ BufferHeapWidth b' ∧
          BufferHeapWritable b' ∧ BufferBytes m' b' bs ∧ b'.len = b.len := by
  unfold appendShortFloatM at h
  cases he : ensure m b floatShortReserve with
  | none => rw [he] at h; cases h
  | some p =>
      obtain ⟨m1, b1⟩ := p
      rw [he] at h
      dsimp only at h
      have hpfull := hEnsure m b floatShortReserve m1 b1 hwf hb
        (bufferHeapWidth_of_writable hbw) hneed he
      obtain ⟨hpostE, hprefixB, hprefixI, hown, hwidth1, hm1wf⟩ := hpfull
      obtain ⟨hneedLe, hlen1, hcapLe, hwell1, hstor, hid⟩ :=
        hpostE hneed hb.lenLeCap hb.inlineCap
      have hbw1out : BufferHeapWritable b1 :=
        hFrame.writable m b floatShortReserve m1 b1 hwf hb hneed hbw he
      cases hs : r.shortForm value with
      | none =>
          simp only [hs] at h
          have hp := Option.some.inj h
          obtain ⟨hflag, hp2⟩ := Prod.mk.inj hp
          obtain ⟨hm, hb'eq⟩ := Prod.mk.inj hp2
          subst flag
          subst m'
          subst b'
          dsimp only
          refine ⟨rfl, hm1wf, hwell1, hwidth1, hbw1out, ?_, hlen1⟩
          refine ⟨hlen1.trans hbytes.1, ?_⟩
          intro k hk
          have hkold : k < b.len := by omega
          refine ⟨?_, hprefixI k hkold⟩
          rw [hprefixB k hkold]
          exact (hbytes.2 k hkold).1
      | some text =>
          simp only [hs] at h
          cases hset : setBytes m1 b1 b1.len text.toList with
          | none => rw [hset] at h; cases h
          | some q =>
              obtain ⟨m2, b2⟩ := q
              rw [hset] at h
              dsimp only at h
              have hp := Option.some.inj h
              obtain ⟨hflag, hp2⟩ := Prod.mk.inj hp
              obtain ⟨hm, hb'eq⟩ := Prod.mk.inj hp2
              subst flag
              subst m'
              subst b'
              dsimp only
              have hbound := hBound value text hs
              have hlenText : text.toList.length = text.length := by
                simp [toList_length, length_eq_size]
              have hk : ∀ i, i < text.toList.length → b1.len + i < b1.cap := by
                intro i hi
                have hi' : i < text.length := by omega
                have hle := hneedLe
                omega
              obtain ⟨hm2wf, hb2len, hb2cap, hb2heap, hb2wf, hstore, hframeB,
                hframeI, hmeq⟩ := setBytes_spec hm1wf hwell1 hwidth1 hk hset
              have hwidthFinal : BufferHeapWidth { b2 with len := b1.len + text.toList.length } := by
                intro p hp
                apply hwidth1 p
                have hp' : b2.heap = some p := by simpa using hp
                rw [hb2heap] at hp'
                exact hp'
              have hbw2 : BufferHeapWritable b2 := by
                intro p hp
                apply hbw1out p
                rw [hb2heap] at hp
                exact hp
              have hbwFinal : BufferHeapWritable { b2 with len := b1.len + text.toList.length } := by
                intro p hp
                exact hbw2 p (by simpa using hp)
              have hbytesFinal := bufferBytes_after_store_append hbytes hlen1
                hprefixB hprefixI hm1wf hwell1 hwidth1 hk hset rfl
              have hlenle : b1.len + text.toList.length ≤ b2.cap := by
                rw [hb2cap]
                have hboundLen : text.toList.length ≤ floatShortReserve := by
                  rw [hlenText]
                  exact hbound
                omega
              have hbFinal : BufferWellFormed m2
                  { b2 with len := b1.len + text.toList.length } := by
                refine ⟨hlenle, hb2wf.inlineCap, hb2wf.heapLive,
                  hb2wf.heapOffset, hb2wf.heapExtent, ?_⟩
                intro p c hp hc hgen k hklt
                have hk' : k < (bs ++ text.toList).length := by
                  have := hbytesFinal.1.1
                  omega
                have hbi := (hbytesFinal.1.2 k (by rw [hbytesFinal.1.1]; exact hk')).2
                unfold BufferInit at hbi
                rw [hp] at hbi
                obtain ⟨c', hc', hgen', hinit'⟩ := hbi
                have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
                rw [hcc] at hinit'
                exact hinit'
              refine ⟨text, rfl, hm2wf, hbFinal, hwidthFinal, hbwFinal,
                hbytesFinal.1, hbytesFinal.2⟩

/-- The `appendShortFloat` failure is only the initial ensure refusal when the
short-form bound and ensure contract hold. -/
theorem appendShortFloatM_none
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (r : FloatRenderers)
    {m : Mem} {b : BufferState} {value : Float}
    (hwf : m.WF) (hb : BufferWellFormed m b) (hbw : BufferHeapWritable b)
    (hneed : b.len + floatShortReserve < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hBound : ShortFormBound r)
    (h : appendShortFloatM ensure r m b value = none) :
    ensure m b floatShortReserve = none := by
  unfold appendShortFloatM at h
  cases he : ensure m b floatShortReserve with
  | none => rfl
  | some p =>
      obtain ⟨m1, b1⟩ := p
      rw [he] at h
      dsimp only at h
      have hpfull := hEnsure m b floatShortReserve m1 b1 hwf hb
        (bufferHeapWidth_of_writable hbw) hneed he
      obtain ⟨hpostE, hprefixB, hprefixI, hown, hwidth1, hm1wf⟩ := hpfull
      obtain ⟨hneedLe, hlen1, hcapLe, hwell1, hstor, hid⟩ :=
        hpostE hneed hb.lenLeCap hb.inlineCap
      have hbw1out : BufferHeapWritable b1 :=
        hFrame.writable m b floatShortReserve m1 b1 hwf hb hneed hbw he
      cases hs : r.shortForm value with
      | none => simp [hs] at h
      | some text =>
          simp only [hs] at h
          have hbound := hBound value text hs
          have hlenText : text.toList.length = text.length := by
            simp [toList_length, length_eq_size]
          have hk : ∀ i, i < text.toList.length → b1.len + i < b1.cap := by
            intro i hi
            have hi' : i < text.length := by omega
            have hle := hneedLe
            omega
          obtain ⟨m', b', hset⟩ :=
            setBytes_some hm1wf hwell1 hbw1out hk
          rw [hset] at h
          cases h

/-- The source-level outcome of `Encoder.floatValue`: accepted calls carry the
receiver state, and refusals carry the receiver state the source reached. -/
inductive EncoderFloatOutcome where
  | ok (e : EncoderState) (m : Mem)
  | error (err : SourceError) (e : EncoderState) (m : Mem)

/-- The source `Encoder.floatValue`: finite check, then `appendShortFloat`, else
the supplied scientific renderer and `appendSlice`. -/
def floatValueRun
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (r : FloatRenderers) (m : Mem) (e : EncoderState) (value : Float) :
    EncoderFloatOutcome :=
  if Float.isFinite value = false then
    .error .nonFiniteFloat e m
  else
    match appendShortFloatM ensure r m e.buf value with
    | none => .error .noMemory e m
    | some (true, m1, b1) => .ok { e with buf := b1 } m1
    | some (false, m1, b1) =>
        match appendSliceM ensure m1 b1 (r.scientific value).toList with
        | none => .error .noMemory { e with buf := b1 } m1
        | some (m2, b2) => .ok { e with buf := b2 } m2

/-- The source `floatValue` refines D1's value-text policy over the supplied
renderers: finite values append exactly `r.valueText value`, non-finite values
refuse `NonFiniteFloat`, and allocation failure maps to `NoMemory`. -/
theorem floatValue_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (r : FloatRenderers)
    {m : Mem} {e : EncoderState} {bs : List UInt8} {value : Float}
    (hwf : m.WF) (hb : BufferWellFormed m e.buf)
    (hbw : BufferHeapWritable e.buf) (hbytes : BufferBytes m e.buf bs)
    (hneed : e.buf.len + floatShortReserve < 2 ^ 64)
    (hneedSci : e.buf.len + (r.scientific value).toList.length < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hBound : ShortFormBound r)
    (hValue : ValueTextPolicy r) :
    match floatValueRun ensure r m e value with
    | .ok e' m' =>
        Float.isFinite value = true ∧
        BufferBytes m' e'.buf (bs ++ (r.valueText value).toList) ∧
        e'.buf.len = e.buf.len + (r.valueText value).toList.length ∧
        e'.guard = e.guard ∧ e'.kinds = e.kinds ∧
        e'.hasItems = e.hasItems ∧ e'.opts = e.opts
    | .error err e' m' =>
        (err = .nonFiniteFloat ∧ Float.isFinite value = false ∧
            e' = e ∧ m' = m) ∨
          err = .noMemory := by
  unfold floatValueRun
  by_cases hfin : Float.isFinite value = false
  · rw [if_pos hfin]
    exact Or.inl ⟨rfl, hfin, rfl, rfl⟩
  · rw [if_neg hfin]
    have hfinT : Float.isFinite value = true := by
      cases hv : Float.isFinite value <;> simp_all
    cases happ : appendShortFloatM ensure r m e.buf value with
    | none =>
        exact Or.inr rfl
    | some p =>
        obtain ⟨flag, m1, b1⟩ := p
        cases flag with
        | true =>
            have hspec := appendShortFloat_spec ensure r hwf hb hbw hbytes
              hneed hEnsure hFrame hBound happ
            obtain ⟨text, hs, hm1wf, hb1wf, hwidth1, hbw1, hbytes1, hlen1⟩ :=
              hspec
            have hvalText : r.valueText value = text := by
              have hV := hValue value hfinT
              rw [hs] at hV
              exact hV
            refine ⟨hfinT, ?_, ?_, rfl, rfl, rfl, rfl⟩
            · rw [hvalText]
              exact hbytes1
            · rw [hvalText]
              exact hlen1
        | false =>
            have hspec := appendShortFloat_spec ensure r hwf hb hbw hbytes
              hneed hEnsure hFrame hBound happ
            obtain ⟨hs, hm1wf, hb1wf, hwidth1, hbw1, hbytes1, hlen1⟩ :=
              hspec
            dsimp only
            cases hsci : appendSliceM ensure m1 b1 (r.scientific value).toList with
            | none => exact Or.inr rfl
            | some q =>
                obtain ⟨m2, b2⟩ := q
                have hneed' : b1.len + (r.scientific value).toList.length < 2 ^ 64 := by
                  omega
                have hslice := appendSlice_spec ensure hm1wf hb1wf hwidth1
                  hbytes1 hneed' hEnsure hsci
                obtain ⟨hbytes2, hlen2⟩ := hslice
                have hvalText : r.valueText value = r.scientific value := by
                  have hV := hValue value hfinT
                  rw [hs] at hV
                  exact hV
                refine ⟨hfinT, ?_, ?_, rfl, rfl, rfl, rfl⟩
                · rw [hvalText]
                  exact hbytes2
                · rw [hvalText]
                  change b2.len = e.buf.len + (r.scientific value).toList.length
                  omega
/-- The state-carrying `appendBytes` transcription: `sync`/refill refusal keeps
the state the source reached, and the store advances the pending count. -/
def appendBytesTail
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (c : CursorState) (s : List UInt8) : CursorStep :=
  if s.length = 0 then .ok m c
  else
    match (if s.length > c.room then refillTail ensure m c s.length else .ok m c) with
    | .fail m1 c1 => .fail m1 c1
    | .ok m1 c1 =>
        match setBytes m1 c1.buf c1.used s with
        | none => .fail m1 c1
        | some r => .ok r.1 { buf := r.2, pending := c1.pending + s.length }

theorem appendBytesTail_ok_appendBytesM
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {s : List UInt8} {m' : Mem} {c' : CursorState}
    (h : appendBytesTail ensure m c s = .ok m' c') :
    appendBytesM ensure m c s = some (m', c') := by
  unfold appendBytesTail at h
  by_cases hnil : s.length = 0
  · rw [if_pos hnil] at h
    obtain ⟨hm, hc⟩ := cursorStep_ok_eq h
    subst hm
    subst hc
    unfold appendBytesM
    rw [if_pos hnil]
  · rw [if_neg hnil] at h
    by_cases hbig : s.length > c.room
    · rw [if_pos hbig] at h
      cases hr : refillTail ensure m c s.length with
      | fail m1 c1 => simp [hr] at h
      | ok m1 c1 =>
          simp only [hr] at h
          cases hs : setBytes m1 c1.buf c1.used s with
          | none => simp [hs] at h
          | some r =>
              obtain ⟨m2, b2⟩ := r
              simp only [hs] at h
              obtain ⟨hm, hc⟩ := cursorStep_ok_eq h
              subst hm
              subst hc
              unfold appendBytesM
              rw [if_neg hnil, if_pos hbig]
              simp [hr, refillTail_ok_refillM ensure hr, hs]
    · rw [if_neg hbig] at h
      cases hs : setBytes m c.buf c.used s with
      | none => simp [hs] at h
      | some r =>
          obtain ⟨m2, b2⟩ := r
          simp only [hs] at h
          obtain ⟨hm, hc⟩ := cursorStep_ok_eq h
          subst hm
          subst hc
          unfold appendBytesM
          rw [if_neg hnil, if_neg hbig]
          simp [hs]

theorem appendBytesTail_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {c : CursorState} {s : List UInt8} {bs : List UInt8}
    {m' : Mem} {c' : CursorState}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf) (hneed : c.used + s.length < 2 ^ 64)
    (h : appendBytesTail ensure m c s = .ok m' c') :
    m'.WF ∧ CursorWellFormed m' c' ∧ CursorBytes m' c' (bs ++ s) ∧
      BufferHeapWritable c'.buf ∧ c'.used = c.used + s.length :=
  appendBytes_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed
    (appendBytesTail_ok_appendBytesM ensure h)

/-- The source-level outcome of `Cursor.putFloat`. -/
inductive CursorFloatOutcome where
  | ok (c : CursorState) (m : Mem)
  | error (err : SourceError) (c : CursorState) (m : Mem)

/-- The source `Cursor.putFloat`: finite check, optional refill to the reserve,
the supplied short form, else the supplied scientific renderer and
`appendBytes`. -/
def putFloatTail
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (r : FloatRenderers) (m : Mem) (c : CursorState) (value : Float) :
    CursorFloatOutcome :=
  if Float.isFinite value = false then
    .error .nonFiniteFloat c m
  else
    match (if c.room < floatShortReserve then
        refillTail ensure m c floatShortReserve else .ok m c) with
    | .fail m1 c1 => .error .noMemory c1 m1
    | .ok m1 c1 =>
        match r.shortForm value with
        | some text =>
            match putUncheckedM m1 c1 text.toList with
            | some r2 => .ok r2.2 r2.1
            | none => .error .noMemory c1 m1
        | none =>
            match appendBytesTail ensure m1 c1 (r.scientific value).toList with
            | .ok m2 c2 => .ok c2 m2
            | .fail m2 c2 => .error .noMemory c2 m2

/-- The source `Cursor.putFloat` refines D1's value-text policy over the
supplied renderers: accepted calls advance the cursor by exactly
`r.valueText value`, and refusals are the non-finite refusal or allocation
failure with the state the source reached. -/
theorem putFloat_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (r : FloatRenderers)
    {m : Mem} {c : CursorState} {bs : List UInt8} {value : Float}
    (hwf : m.WF) (hc : CursorWellFormed m c) (hbytes : CursorBytes m c bs)
    (hEnsure : BufferEnsureFullTarget ensure)
    (hFrame : EnsureFrame ensure)
    (hbw : BufferHeapWritable c.buf)
    (hneed : c.used + floatShortReserve < 2 ^ 64)
    (hneedSci : c.used + (r.scientific value).toList.length < 2 ^ 64)
    (hBound : ShortFormBound r)
    (hValue : ValueTextPolicy r) :
    match putFloatTail ensure r m c value with
    | .ok c' m' =>
        Float.isFinite value = true ∧
        m'.WF ∧ CursorWellFormed m' c' ∧
        CursorBytes m' c' (bs ++ (r.valueText value).toList) ∧
        BufferHeapWritable c'.buf ∧
        c'.used = c.used + (r.valueText value).toList.length
    | .error err c' m' =>
        (err = .nonFiniteFloat ∧ Float.isFinite value = false ∧
            c' = c ∧ m' = m) ∨
          err = .noMemory := by
  unfold putFloatTail
  by_cases hfin : Float.isFinite value = false
  · rw [if_pos hfin]
    exact Or.inl ⟨rfl, hfin, rfl, rfl⟩
  · rw [if_neg hfin]
    have hfinT : Float.isFinite value = true := by
      cases hv : Float.isFinite value <;> simp_all
    by_cases hlow : c.room < floatShortReserve
    · rw [if_pos hlow]
      cases hr : refillTail ensure m c floatShortReserve with
      | fail m1 c1 => simp
      | ok m1 c1 =>
          simp only [hr]
          obtain ⟨hm1wf, hc1, hbytes1, hbw1, hpending1, hroom1⟩ :=
            refillTail_spec ensure hwf hc hbytes hEnsure hFrame hbw hneed hr
          have hused1 : c1.used = c.used := by
            have h1 := hbytes1.1
            have h0 := hbytes.1
            omega
          have hneedSci1 : c1.used + (r.scientific value).toList.length < 2 ^ 64 := by
            omega
          cases hs : r.shortForm value with
          | some text =>
              simp only [hs]
              have hbound := hBound value text hs
              have hlenText : text.toList.length = text.length := by
                simp [toList_length, length_eq_size]
              have hroomText : text.toList.length ≤ c1.room := by
                rw [hlenText]
                omega
              cases hp : putUncheckedM m1 c1 text.toList with
              | none => simp
              | some r2 =>
                  obtain ⟨m2, c2⟩ := r2
                  simp only [hp]
                  have hspec := putUnchecked_spec hm1wf hc1 hbytes1 hbw1 hroomText hp
                  obtain ⟨hm2wf, hc2, hbytes2, hbw2, hcap2⟩ := hspec
                  have hvalText : r.valueText value = text := by
                    have hV := hValue value hfinT
                    rw [hs] at hV
                    exact hV
                  refine ⟨hfinT, hm2wf, hc2, ?_, hbw2, ?_⟩
                  · rw [hvalText]
                    exact hbytes2
                  · rw [hvalText]
                    have hused2 : c2.used = c.used + text.toList.length := by
                      have h2 := hbytes2.1
                      simp only [List.length_append] at h2
                      have h0 := hbytes.1
                      omega
                    exact hused2
          | none =>
              simp only [hs]
              cases hsci : appendBytesTail ensure m1 c1 (r.scientific value).toList with
              | fail m2 c2 => simp
              | ok m2 c2 =>
                  simp only [hsci]
                  have hspec := appendBytesTail_spec ensure hm1wf hc1 hbytes1
                    hEnsure hFrame hbw1 hneedSci1 hsci
                  obtain ⟨hm2wf, hc2, hbytes2, hbw2, hused2⟩ := hspec
                  have hvalText : r.valueText value = r.scientific value := by
                    have hV := hValue value hfinT
                    rw [hs] at hV
                    exact hV
                  refine ⟨hfinT, hm2wf, hc2, ?_, hbw2, ?_⟩
                  · rw [hvalText]
                    exact hbytes2
                  · rw [hvalText]
                    rw [hused2, hused1]
    · rw [if_neg hlow]
      simp only
      cases hs : r.shortForm value with
      | some text =>
          simp only [hs]
          have hbound := hBound value text hs
          have hlenText : text.toList.length = text.length := by
            simp [toList_length, length_eq_size]
          have hroomText : text.toList.length ≤ c.room := by
            rw [hlenText]
            omega
          cases hp : putUncheckedM m c text.toList with
          | none => simp
          | some r2 =>
              obtain ⟨m2, c2⟩ := r2
              simp only [hp]
              have hspec := putUnchecked_spec hwf hc hbytes hbw hroomText hp
              obtain ⟨hm2wf, hc2, hbytes2, hbw2, hcap2⟩ := hspec
              have hvalText : r.valueText value = text := by
                have hV := hValue value hfinT
                rw [hs] at hV
                exact hV
              refine ⟨hfinT, hm2wf, hc2, ?_, hbw2, ?_⟩
              · rw [hvalText]
                exact hbytes2
              · rw [hvalText]
                have hused2 : c2.used = c.used + text.toList.length := by
                  have h2 := hbytes2.1
                  simp only [List.length_append] at h2
                  have h0 := hbytes.1
                  omega
                exact hused2
      | none =>
          simp only [hs]
          cases hsci : appendBytesTail ensure m c (r.scientific value).toList with
          | fail m2 c2 => simp
          | ok m2 c2 =>
              simp only [hsci]
              have hspec := appendBytesTail_spec ensure hwf hc hbytes
                hEnsure hFrame hbw hneedSci hsci
              obtain ⟨hm2wf, hc2, hbytes2, hbw2, hused2⟩ := hspec
              have hvalText : r.valueText value = r.scientific value := by
                have hV := hValue value hfinT
                rw [hs] at hV
                exact hV
              refine ⟨hfinT, hm2wf, hc2, ?_, hbw2, ?_⟩
              · rw [hvalText]
                exact hbytes2
              · rw [hvalText]
                exact hused2

#print axioms encoderFloat_pin_shape
#print axioms pow10F64_source_denotation
#print axioms encoderDecl_denotation
#print axioms appendShortFloat_spec
#print axioms appendShortFloatM_none
#print axioms floatValue_spec
#print axioms putFloat_pin_shape
#print axioms appendBytesTail_ok_appendBytesM
#print axioms appendBytesTail_spec
#print axioms putFloat_spec

end Zjson.Theory.ZigSubset.Encoder
