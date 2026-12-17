/-
Source-level denotations for the shipped `Encoder` receiver/method bodies
(`python/src/zigolean_dumps.zig:1300-1417`): container `open`, integer text
`intMagnitude`/`intDecimal`, and string `stringValue`.

Each method is pinned by its exact source text and SHA-256 digest and
transcribed over the existing M1 buffer/cursor/guard state records.  The
transcriptions keep the shipped receiver fields (`buf`, `guard`, `kinds`,
`has_items`, `opts`) explicit; `open` composes the proved `Guard.push` source
relation and its two field writes, `intMagnitude` and `intDecimal` compose the
buffer appender refinements and the proved decimal-bound check, and
`stringValue` composes the cursor `putString` writer and `sync`.  The remaining
non-float `Encoder` method bodies (`deinit`, `top`, `close`, the bracket
writers, `nullValue`, `boolValue`) and the cursor newline/bracket writers are
source-refined in `EncoderTailSource`; `floatValue` and the `Encoder` field
declaration are refined over the supplied renderers and default field
initializers in `EncoderFloatSource`.
-/
import Zjson.Theory.ZigSubset.Encoder.DecimalTextSource
import Zjson.Theory.ZigSubset.Encoder.BufferSource
import Zjson.Theory.ZigSubset.Encoder.CursorSource
import Zjson.Theory.ZigSubset.Encoder.GuardSource
import Zjson.Theory.ZigSubset.Encoder.StringSource
import Zjson.Theory.ZigSubset.Encoder.OptionsSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

/-- Exact text of `Encoder.open` (`python/src/zigolean_dumps.zig:1300-1312`),
sha256 `448b8cab962a0786425bd80b6ea03b1c0b475da24cdd0f5f87c2a227158c0319`. -/
def openSourceText : String :=
  "    inline fn open(\n" ++
  "        self: *Encoder,\n" ++
  "        id: *const anyopaque,\n" ++
  "        kind: ContainerKind,\n" ++
  "        comptime pretty: bool,\n" ++
  "    ) EncodeError!void {\n" ++
  "        const depth = try self.guard.push(id);\n" ++
  "        self.kinds[depth] = kind;\n" ++
  "        // Only the pretty writer ever reads this slot back.\n" ++
  "        if (comptime pretty) {\n" ++
  "            if (self.opts.indent_2) self.has_items[depth] = false;\n" ++
  "        }\n" ++
  "    }\n"

def openSha256 : String :=
  "448b8cab962a0786425bd80b6ea03b1c0b475da24cdd0f5f87c2a227158c0319"

/-- Exact text of `Encoder.intMagnitude`
(`python/src/zigolean_dumps.zig:1389-1392`),
sha256 `3a62761b88c751921651f434ff4a7006ec4c289fcdcb2078bd738c5509edd73d`. -/
def intMagnitudeSourceText : String :=
  "    pub inline fn intMagnitude(self: *Encoder, negative: bool, magnitude: u64) EncodeError!void {\n" ++
  "        if (self.opts.strict_integer and magnitude > max_strict_integer) return error.StrictInteger;\n" ++
  "        try self.buf.appendInt(negative, magnitude);\n" ++
  "    }\n"

def intMagnitudeSha256 : String :=
  "3a62761b88c751921651f434ff4a7006ec4c289fcdcb2078bd738c5509edd73d"

/-- Exact text of `Encoder.intDecimal`
(`python/src/zigolean_dumps.zig:1395-1398`),
sha256 `f217f85306b20dab816a060d9702f38d618c18baacfe30a58bad3c79bd2d5a87`. -/
def intDecimalSourceText : String :=
  "    pub fn intDecimal(self: *Encoder, value: []const u8) EncodeError!void {\n" ++
  "        if (self.opts.strict_integer and !decimalWithin53(value)) return error.StrictInteger;\n" ++
  "        try self.buf.appendSlice(value);\n" ++
  "    }\n"

def intDecimalSha256 : String :=
  "f217f85306b20dab816a060d9702f38d618c18baacfe30a58bad3c79bd2d5a87"

/-- Exact text of `Encoder.stringValue`
(`python/src/zigolean_dumps.zig:1413-1417`),
sha256 `076b6115233c91eefc6286c84c69eb283f8e168bcbfcc7cf26451c223eabba09`. -/
def stringValueSourceText : String :=
  "    pub fn stringValue(self: *Encoder, value: []const u8) EncodeError!void {\n" ++
  "        var c = Cursor.init(&self.buf);\n" ++
  "        try c.putString(value);\n" ++
  "        c.sync();\n" ++
  "    }\n"

def stringValueSha256 : String :=
  "076b6115233c91eefc6286c84c69eb283f8e168bcbfcc7cf26451c223eabba09"

theorem open_pin_shape : openSourceText.length > 0 ∧ openSha256.length = 64 := by decide
theorem intMagnitude_pin_shape :
    intMagnitudeSourceText.length > 0 ∧ intMagnitudeSha256.length = 64 := by decide
theorem intDecimal_pin_shape :
    intDecimalSourceText.length > 0 ∧ intDecimalSha256.length = 64 := by decide
theorem stringValue_pin_shape :
    stringValueSourceText.length > 0 ∧ stringValueSha256.length = 64 := by decide

/-! ## Encoder receiver state -/

inductive ContainerKind where
  | array
  | object
deriving DecidableEq, Repr

/-- The shipped `Encoder` live fields: the output buffer, the open-container
guard, the kind and item flags indexed by depth, and the option bits. -/
structure EncoderState where
  buf : BufferState
  guard : GuardState
  kinds : Nat → ContainerKind
  hasItems : Nat → Bool
  opts : SourceOptions

/-- `max_strict_integer` (`python/src/zigolean_dumps.zig:235`). -/
def maxStrictInteger : Nat := 9007199254740991

/-! ## `open` -/

/-- The source `Encoder.open` over the receiver state: `Guard.push` first, then
the `kinds` write and the pretty/indent `has_items` write. -/
def openSource (e : EncoderState) (key : Nat) (kind : ContainerKind) (pretty : Bool) :
    Except SourceError (Nat × EncoderState) :=
  match guardPushSource e.guard key with
  | .error err => .error err
  | .ok (depth, g') =>
      let e1 : EncoderState :=
        { e with
          guard := g'
          kinds := fun i => if i = depth then kind else e.kinds i
          hasItems := fun i =>
            if pretty = true ∧ e.opts.indent2 = true ∧ i = depth then false
            else e.hasItems i }
      .ok (depth, e1)

theorem open_source_refines (e : EncoderState) (key : Nat) (kind : ContainerKind)
    (pretty : Bool) (hinv : GuardInv e.guard) :
    match openSource e key kind pretty with
    | .ok (depth, e') =>
        depth = e.guard.depth ∧ e'.guard.depth = e.guard.depth + 1 ∧
        e'.guard.inStack key ∧ GuardInv e'.guard ∧
        e'.kinds depth = kind ∧
        (∀ i, i ≠ depth → e'.kinds i = e.kinds i) ∧
        e'.opts = e.opts ∧
        e'.hasItems depth =
          (if pretty = true ∧ e.opts.indent2 = true then false else e.hasItems depth) ∧
        (∀ i, i ≠ depth → e'.hasItems i = e.hasItems i)
    | .error err =>
        (err = .depthExceeded ∧ 1024 ≤ e.guard.depth) ∨
        (err = .circularReference ∧ e.guard.depth < 1024 ∧ e.guard.inStack key) := by
  unfold openSource
  cases hpush : guardPushSource e.guard key with
  | error err =>
      dsimp only
      rcases guardPushSource_error_eq hpush with rfl | rfl
      · exact Or.inl ⟨rfl, guardPushSource_depth_of_error hpush⟩
      · refine Or.inr ⟨rfl, ?_, guardPushSource_circular_of_error hinv hpush⟩
        by_cases hge : 1024 ≤ e.guard.depth
        · rw [guardPushSource_depth hge] at hpush
          cases hpush
        · omega
  | ok r =>
      obtain ⟨depth, g'⟩ := r
      dsimp only
      have hokiff := guardPushSource_ok_iff.mp hpush
      have hlt : e.guard.depth < 1024 := hokiff.1
      have hfresh : ¬ e.guard.inStack key := by
        intro hmem
        have hrep := guardPushSource_repeat hinv hlt hmem
        rw [hrep] at hpush
        cases hpush
      obtain ⟨idx, g'', hok, hidx, hdepth'', hinstack'', hinv'', -, -, -⟩ :=
        guardPushSource_fresh hinv hlt hfresh
      have hsame : (Except.ok (depth, g') : Except SourceError (Nat × GuardState)) =
          Except.ok (idx, g'') := hpush.symm.trans hok
      have hpair : (depth, g') = (idx, g'') := by
        injection hsame with hpair
      obtain ⟨hd, hg⟩ := Prod.mk.inj hpair
      refine ⟨hd.trans hidx, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
      · show g'.depth = e.guard.depth + 1
        rw [hg]
        exact hdepth''
      · show g'.inStack key
        rw [hg]
        exact hinstack''
      · show GuardInv g'
        rw [hg]
        exact hinv''
      · show (if depth = depth then kind else e.kinds depth) = kind
        simp
      · intro i hi
        show (if i = depth then kind else e.kinds i) = e.kinds i
        simp [hi]
      · show
          (if pretty = true ∧ e.opts.indent2 = true ∧ depth = depth then false
           else e.hasItems depth) =
            (if pretty = true ∧ e.opts.indent2 = true then false else e.hasItems depth)
        simp
      · intro i hi
        show
          (if pretty = true ∧ e.opts.indent2 = true ∧ i = depth then false
           else e.hasItems i) = e.hasItems i
        simp [hi]

/-! ## `intMagnitude` -/

/-- The source `Encoder.intMagnitude`: the strict-integer guard, then the
buffer integer appender. -/
def intMagnitudeRun
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (negative : Bool) (magnitude : Nat) :
    SourceOutcome EncoderState :=
  if e.opts.strictInteger && magnitude > maxStrictInteger then
    .error .strictInteger m
  else
    match appendIntM ensure m e.buf negative magnitude with
    | some (m', b') => .ok ({ e with buf := b' }) m'
    | none => .error .noMemory m

theorem intMagnitude_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {negative : Bool} {magnitude : Nat} {bs : List UInt8}
    (hwf : m.WF) (hb : BufferWellFormed m e.buf) (hbw : BufferHeapWidth e.buf)
    (hbytes : BufferBytes m e.buf bs)
    (hneed12 : e.buf.len + 12 < 2 ^ 64)
    (hneedN : e.buf.len + (intSpellingD1 negative magnitude).length < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure) :
    match intMagnitudeRun ensure m e negative magnitude with
    | .ok e' m' =>
        BufferBytes m' e'.buf (bs ++ intSpellingD1 negative magnitude) ∧
        e'.opts = e.opts ∧ e'.guard = e.guard ∧ e'.kinds = e.kinds ∧
        e'.hasItems = e.hasItems
    | .error err m' =>
        m' = m ∧
          ((err = .strictInteger ∧ e.opts.strictInteger = true ∧
              magnitude > maxStrictInteger) ∨
           err = .noMemory)
    | .fault _ _ => False := by
  unfold intMagnitudeRun
  by_cases hguard :
      (e.opts.strictInteger && decide (magnitude > maxStrictInteger)) = true
  · rw [if_pos hguard]
    have hst : e.opts.strictInteger = true := by
      cases hs : e.opts.strictInteger <;> simp [hs] at hguard ⊢
    have hmag : magnitude > maxStrictInteger := by
      cases hm : decide (magnitude > maxStrictInteger) <;> simp [hm] at hguard ⊢
      exact of_decide_eq_true hm
    exact ⟨rfl, Or.inl ⟨rfl, hst, hmag⟩⟩
  · rw [if_neg hguard]
    cases ha : appendIntM ensure m e.buf negative magnitude with
    | none => exact ⟨rfl, Or.inr rfl⟩
    | some r =>
        obtain ⟨m', b'⟩ := r
        have hspec := appendInt_spec ensure hwf hb hbw hbytes hneed12 hneedN
          hEnsure ha
        exact ⟨hspec, rfl, rfl, rfl, rfl⟩

/-! ## `intDecimal` -/

def intDecimalRun
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (value : List UInt8) :
    SourceOutcome EncoderState :=
  if e.opts.strictInteger && !decimalWithin53Text value then
    .error .strictInteger m
  else
    match appendSliceM ensure m e.buf value with
    | some (m', b') => .ok ({ e with buf := b' }) m'
    | none => .error .noMemory m

theorem intDecimal_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {value : List UInt8} {bs : List UInt8}
    (hwf : m.WF) (hb : BufferWellFormed m e.buf) (hbw : BufferHeapWidth e.buf)
    (hbytes : BufferBytes m e.buf bs)
    (hneed : e.buf.len + value.length < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure) :
    match intDecimalRun ensure m e value with
    | .ok e' m' =>
        BufferBytes m' e'.buf (bs ++ value) ∧
        e'.buf.len = e.buf.len + value.length ∧
        e'.opts = e.opts ∧ e'.guard = e.guard ∧ e'.kinds = e.kinds ∧
        e'.hasItems = e.hasItems
    | .error err m' =>
        m' = m ∧
          ((err = .strictInteger ∧ e.opts.strictInteger = true ∧
              decimalWithin53Text value = false) ∨
           err = .noMemory)
    | .fault _ _ => False := by
  unfold intDecimalRun
  by_cases hguard :
      (e.opts.strictInteger && !decimalWithin53Text value) = true
  · rw [if_pos hguard]
    have hst : e.opts.strictInteger = true := by
      cases hs : e.opts.strictInteger <;> simp [hs] at hguard ⊢
    have hdec : decimalWithin53Text value = false := by
      cases hd : decimalWithin53Text value <;> simp [hd] at hguard ⊢
    exact ⟨rfl, Or.inl ⟨rfl, hst, hdec⟩⟩
  · rw [if_neg hguard]
    cases ha : appendSliceM ensure m e.buf value with
    | none => exact ⟨rfl, Or.inr rfl⟩
    | some r =>
        obtain ⟨m', b'⟩ := r
        have hspec := appendSlice_spec ensure hwf hb hbw hbytes hneed hEnsure ha
        obtain ⟨hbytes', hlen'⟩ := hspec
        exact ⟨hbytes', hlen', rfl, rfl, rfl, rfl⟩

/-! ## `stringValue` -/

def cursorInit (b : BufferState) : CursorState :=
  { buf := b, pending := 0 }

def stringValueM
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (value : List UInt8) :
    Option (Mem × EncoderState) :=
  match putStringM ensure m (cursorInit e.buf) value with
  | none => none
  | some (m', c') =>
      let c2 := (syncM m' c').2
      some (m', { e with buf := c2.buf })

def stringValueRun
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    (m : Mem) (e : EncoderState) (value : List UInt8) :
    SourceOutcome EncoderState :=
  match stringValueM ensure m e value with
  | some (m', e') => .ok e' m'
  | none => .error .noMemory m

theorem stringValue_spec
    (ensure : Mem → BufferState → Nat → Option (Mem × BufferState))
    {m : Mem} {e : EncoderState} {value : List UInt8} {bs : List UInt8}
    (hwf : m.WF) (hb : BufferWellFormed m e.buf)
    (hbw : BufferHeapWritable e.buf) (hbytes : BufferBytes m e.buf bs)
    (hneed : e.buf.len + 6 * value.length + 32 < 2 ^ 64)
    (hEnsure : BufferEnsureFullTarget ensure) (hFrame : EnsureFrame ensure) :
    match stringValueRun ensure m e value with
    | .ok e' m' =>
        m'.WF ∧ BufferWellFormed m' e'.buf ∧
        BufferHeapWritable e'.buf ∧
        BufferBytes m' e'.buf (bs ++ quotedBody false value) ∧
        e'.guard = e.guard ∧ e'.opts = e.opts ∧ e'.kinds = e.kinds ∧
        e'.hasItems = e.hasItems
    | .error err m' => m' = m ∧ err = .noMemory
    | .fault _ _ => False := by
  unfold stringValueRun stringValueM
  cases hps : putStringM ensure m (cursorInit e.buf) value with
  | none => exact ⟨rfl, rfl⟩
  | some r =>
      obtain ⟨m', c'⟩ := r
      have hbw0 : BufferHeapWritable (cursorInit e.buf).buf := by
        show BufferHeapWritable e.buf
        exact hbw
      have hc0 : CursorWellFormed m (cursorInit e.buf) := by
        refine ⟨hb, ?_⟩
        show e.buf.len + 0 ≤ e.buf.cap
        exact hb.lenLeCap
      have hbytes0 : CursorBytes m (cursorInit e.buf) bs := by
        refine ⟨?_, ?_⟩
        · show bs.length = e.buf.len + 0
          rw [hbytes.1.symm, Nat.add_zero]
        · intro k hk
          show BufferByte m e.buf k = bs.getD k 0 ∧ BufferInit m e.buf k
          exact hbytes.2 k (by simp only [cursorInit, CursorState.used] at hk; omega)
      have hspec := putString_spec ensure hwf hc0 hbytes0 hEnsure hFrame hbw0 hneed hps
      obtain ⟨hm'wf, hc'wf, hbytes', hbw'⟩ := hspec
      have hsync := sync_spec hbytes'
      have hbufwf := syncM_wellFormed hc'wf hbytes'
      have hbwsync : BufferHeapWritable (syncM m' c').2.buf := by
        intro p hp
        exact hbw' p (by simpa only [syncM] using hp)
      exact ⟨hm'wf, hbufwf, hbwsync, hsync.1, rfl, rfl, rfl, rfl⟩

#print axioms open_pin_shape
#print axioms intMagnitude_pin_shape
#print axioms intDecimal_pin_shape
#print axioms stringValue_pin_shape
#print axioms open_source_refines
#print axioms intMagnitude_spec
#print axioms intDecimal_spec
#print axioms stringValue_spec

end Zjson.Theory.ZigSubset.Encoder
