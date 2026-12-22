/-
Source-level denotation for the shipped integer-rounding and short-form
search helpers `roundToInteger` and `writeShortFloat`
(`python/src/zigolean_dumps.zig:470-535`).

Both slices are pinned by exact text and SHA-256 digest.  The models keep the
source branch order over abstract arithmetic/comparison/candidate observations:
`roundToInteger` distinguishes the below-2^52 shift branch (with its exact-tie
nudge) from the `@round` fallback; `writeShortFloat` handles `±0`, the
out-of-range `none` refusal, the integral `m e0` form, and the `k = 1..9`
first-hit search emitting `±m e-k` or `none`.  The concrete f64 IEEE binary64
arithmetic/comparison/conversion realization is named by the revised X3
lowering contract in `EncoderFloatLowering` and tied to the named external
assumption in `EncoderFloatExternalBoundary`; the old D1 `ShortFormPolicy` is
refuted at `leanFloatOps` by `not_shortFormPolicy_leanFloatOps`, and the
corrected shipped contract is `FloatRendererSourceContract` in
`EncoderFloatSourceContract`.  `Encoder.Checks` verifies the source pin
anchors and digest shapes.
-/
import Zjson.Python.Dumps
import Zjson.Theory.ZigSubset.Encoder.IntSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open LeanLLVM.JSON.ByteString

/-! ## Pinned source text -/

/-- Exact text of `roundToInteger`
(`python/src/zigolean_dumps.zig:470-478`),
sha256 `d72aa6b9eed5738e033095f8f2141693b511f6d1670674f17684a298f1b3a657`. -/
def roundToIntegerSourceText : String :=
  "inline fn roundToInteger(value: f64) f64 {\n" ++
  "    const shift = 4503599627370496.0; // 2^52\n" ++
  "    if (value < shift) {\n" ++
  "        var rounded = (value + shift) - shift;\n" ++
  "        if (value - rounded == 0.5) rounded += 1.0;\n" ++
  "        return rounded;\n" ++
  "    }\n" ++
  "    return @round(value);\n" ++
  "}\n"

def roundToIntegerSha256 : String :=
  "d72aa6b9eed5738e033095f8f2141693b511f6d1670674f17684a298f1b3a657"

/-- Exact text of `writeShortFloat`
(`python/src/zigolean_dumps.zig:485-535`),
sha256 `d4c1300c3b13c7ea5e993d9ba3e810f24b5db856d823368a3c39b4a971769a85`. -/
private def writeShortFloatSourceTextTail : String :=
  "    const abs = @abs(value);\n" ++
  "    if (abs == 0) {\n" ++
  "        if (negative) {\n" ++
  "            p[0] = '-';\n" ++
  "            p[1] = '0';\n" ++
  "            p[2] = 'e';\n" ++
  "            p[3] = '0';\n" ++
  "            return 4;\n" ++
  "        }\n" ++
  "        p[0] = '0';\n" ++
  "        p[1] = 'e';\n" ++
  "        p[2] = '0';\n" ++
  "        return 3;\n" ++
  "    }\n" ++
  "    // Below 1e-9 or at/above 1e15 a ten-place mantissa is not an exact\n" ++
  "    // `f64`, so the search cannot succeed.\n" ++
  "    if (abs < 1e-9 or abs >= 1e15) return null;\n" ++
  "    // Only an integer value can be `m / 10^0`; testing that form first lets\n" ++
  "    // every fractional value start the search at one decimal place.\n" ++
  "    if (roundToInteger(abs) == abs) {\n" ++
  "        var q = p + writeDigits(p, negative, @intFromFloat(abs));\n" ++
  "        q[0] = 'e';\n" ++
  "        q[1] = '0';\n" ++
  "        return @intFromPtr(q) + 2 - @intFromPtr(p);\n" ++
  "    }\n" ++
  "    var k: usize = 1;\n" ++
  "    while (k <= 9) : (k += 1) {\n" ++
  "        const scaled = abs * pow10_f64[k];\n" ++
  "        const rounded = roundToInteger(scaled);\n" ++
  "        if (rounded >= 1.0 and rounded <= 9007199254740992.0) {\n" ++
  "            const m: u64 = @intFromFloat(rounded);\n" ++
  "            if (@as(f64, @floatFromInt(m)) / pow10_f64[k] == abs) {\n" ++
  "                var q = p + writeDigits(p, negative, m);\n" ++
  "                q[0] = 'e';\n" ++
  "                q += 1;\n" ++
  "                if (k == 0) {\n" ++
  "                    q[0] = '0';\n" ++
  "                    q += 1;\n" ++
  "                } else {\n" ++
  "                    q[0] = '-';\n" ++
  "                    q += 1;\n" ++
  "                    q += writeDigits(q, false, k);\n" ++
  "                }\n" ++
  "                return @intFromPtr(q) - @intFromPtr(p);\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return null;\n" ++
  "}\n"

def writeShortFloatSourceText : String :=
  ("fn writeShortFloat(p: [*]u8, value: f64) ?usize {\n" ++
   "    const negative = std.math.signbit(value);\n") ++
  writeShortFloatSourceTextTail

def writeShortFloatSha256 : String :=
  "d4c1300c3b13c7ea5e993d9ba3e810f24b5db856d823368a3c39b4a971769a85"

theorem writeShortFloat_pin_shape :
    roundToIntegerSourceText.length > 0 ∧
      writeShortFloatSourceText.length > 0 ∧
      roundToIntegerSha256.length = 64 ∧
      writeShortFloatSha256.length = 64 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  unfold writeShortFloatSourceText
  simp only [String.length_append]
  have h1 : ("fn writeShortFloat(p: [*]u8, value: f64) ?usize {\n").length > 0 := by decide
  omega

/-! ## `roundToInteger` -/

/-- The arithmetic/comparison observations behind `roundToInteger`: whether
`value` is below `2^52`, the shifted-and-shifted-back value, whether the exact
difference equals `0.5`, the nudged value, and the `@round` fallback. -/
structure RoundObs where
  belowShift : Bool
  shiftRounded : Float
  tie : Bool
  nudged : Float
  libRound : Float
deriving Repr, DecidableEq

def roundToIntegerSource (o : RoundObs) : Float :=
  if o.belowShift then
    if o.tie then o.nudged else o.shiftRounded
  else
    o.libRound

theorem roundToInteger_source_denotation (o : RoundObs) :
    roundToIntegerSource o =
      (if o.belowShift then
        (if o.tie then o.nudged else o.shiftRounded)
      else o.libRound) := rfl

theorem roundToInteger_shift_branch (o : RoundObs)
    (hbelow : o.belowShift = true) (htie : o.tie = false) :
    roundToIntegerSource o = o.shiftRounded := by
  simp [roundToIntegerSource, hbelow, htie]

theorem roundToInteger_tie_branch (o : RoundObs)
    (hbelow : o.belowShift = true) (htie : o.tie = true) :
    roundToIntegerSource o = o.nudged := by
  simp [roundToIntegerSource, hbelow, htie]

theorem roundToInteger_lib_branch (o : RoundObs)
    (hbelow : o.belowShift = false) :
    roundToIntegerSource o = o.libRound := by
  simp [roundToIntegerSource, hbelow]

theorem witness_roundToInteger_source :
    roundToIntegerSource
        { belowShift := true, shiftRounded := (2 : Float), tie := false,
          nudged := (3 : Float), libRound := (4 : Float) } = (2 : Float) ∧
      roundToIntegerSource
        { belowShift := true, shiftRounded := (2 : Float), tie := true,
          nudged := (3 : Float), libRound := (4 : Float) } = (3 : Float) ∧
      roundToIntegerSource
        { belowShift := false, shiftRounded := (2 : Float), tie := true,
          nudged := (3 : Float), libRound := (4 : Float) } = (4 : Float) := by
  decide

/-! ## `writeShortFloat` -/

/-- One candidate search step's observations: whether the rounded scaled value
is in the accepted range, its integer magnitude, and whether that magnitude
over the power reproduces the absolute value. -/
structure CandidateObs where
  inRange : Bool
  m : Nat
  roundTrips : Bool
deriving Repr, DecidableEq

/-- The branch observations of `writeShortFloat`. -/
structure ShortObs where
  negative : Bool
  absZero : Bool
  belowMin : Bool
  atLeastMax : Bool
  integerMatch : Bool
  integerMagnitude : Nat
  candidate : Nat → CandidateObs

inductive ShortFloatSourceOutcome
  | none
  | text (bytes : List UInt8)
deriving Repr, DecidableEq

def shortFormBytesList (neg : Bool) (m k : Nat) : List UInt8 :=
  intSpelling neg m ++ [0x65] ++
    (if k = 0 then [0x30] else [0x2D] ++ intSpelling false k)

private theorem data_toList_append (a b : ByteString) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [← ByteString.toList_eq_data_toList (a ++ b), ByteString.toList_append,
    ByteString.toList_eq_data_toList a, ByteString.toList_eq_data_toList b]

theorem shortFormBytesList_eq (neg : Bool) (m k : Nat) :
    shortFormBytesList neg m k = (shortFormBytes neg m k).data.toList := by
  unfold shortFormBytesList shortFormBytes decimalDigits intSpelling
  simp only [decSpelling_eq_decimalDigitList]
  cases neg <;> by_cases hk : k = 0 <;>
    simp [hk, data_toList_append, ByteString.data_toList_literal,
      ByteString.data_toList_empty, List.append_assoc]

def shortSearchAux (o : ShortObs) (k : Nat) : Nat → ShortFloatSourceOutcome
  | 0 => .none
  | fuel + 1 =>
      if k ≤ 9 then
        let c := o.candidate k
        if c.inRange then
          if c.roundTrips then
            .text (shortFormBytesList o.negative c.m k)
          else shortSearchAux o (k + 1) fuel
        else shortSearchAux o (k + 1) fuel
      else .none

def writeShortFloatSource (o : ShortObs) : ShortFloatSourceOutcome :=
  if o.absZero then
    .text (shortFormBytesList o.negative 0 0)
  else if o.belowMin ∨ o.atLeastMax then
    .none
  else if o.integerMatch then
    .text (shortFormBytesList o.negative o.integerMagnitude 0)
  else
    shortSearchAux o 1 9

/-- A candidate `k` hits when both its range and round-trip checks accept. -/
def ShortHit (o : ShortObs) (k : Nat) : Prop :=
  (o.candidate k).inRange = true ∧ (o.candidate k).roundTrips = true

private theorem shortSearchAux_none (o : ShortObs) :
    ∀ k fuel, 1 ≤ k → k + fuel ≤ 10 →
      (∀ j, k ≤ j → j < k + fuel → ¬ ShortHit o j) →
      shortSearchAux o k fuel = .none := by
  intro k fuel
  induction fuel generalizing k with
  | zero =>
      intro _ _ _
      simp [shortSearchAux]
  | succ f ih =>
      intro hk hle hnone
      have hk9 : k ≤ 9 := by omega
      unfold shortSearchAux
      simp only [if_pos hk9]
      have hnot : ¬ ShortHit o k := hnone k (Nat.le_refl k) (by omega)
      cases hin : (o.candidate k).inRange with
      | false =>
          simp only [Bool.false_eq_true, if_false]
          apply ih (k + 1) (by omega) (by omega)
          intro j hj1 hj2
          exact hnone j (by omega) (by omega)
      | true =>
          have hrt : (o.candidate k).roundTrips = false := by
            cases h : (o.candidate k).roundTrips with
            | false => rfl
            | true => exact absurd ⟨hin, h⟩ hnot
          simp only [hin, if_true, hrt, Bool.false_eq_true, if_false]
          apply ih (k + 1) (by omega) (by omega)
          intro j hj1 hj2
          exact hnone j (by omega) (by omega)

theorem shortSearchAux_first_hit (o : ShortObs) :
    ∀ k fuel j, 1 ≤ k → k + fuel ≤ 10 → k ≤ j → j < k + fuel →
      (∀ t, k ≤ t → t < j → ¬ ShortHit o t) →
      ShortHit o j →
      shortSearchAux o k fuel =
        .text (shortFormBytesList o.negative (o.candidate j).m j) := by
  intro k fuel
  induction fuel generalizing k with
  | zero => intro j _ _ _ _ _ _; omega
  | succ f ih =>
      intro j hk hle hkj hjlt hprev hhit
      have hk9 : k ≤ 9 := by omega
      unfold shortSearchAux
      simp only [if_pos hk9]
      by_cases hkjEq : k = j
      · subst hkjEq
        simp [ShortHit] at hhit
        obtain ⟨hin, hrt⟩ := hhit
        simp [hin, hrt]
      · have hkjlt : k < j := by omega
        have hnot : ¬ ShortHit o k := hprev k (Nat.le_refl k) hkjlt
        cases hin : (o.candidate k).inRange with
        | false =>
            simp only [Bool.false_eq_true, if_false]
            apply ih (k + 1) j (by omega) (by omega) (by omega) (by omega)
            · intro t ht1 ht2
              exact hprev t (by omega) ht2
            · exact hhit
        | true =>
            have hrt : (o.candidate k).roundTrips = false := by
              cases h : (o.candidate k).roundTrips with
              | false => rfl
              | true => exact absurd ⟨hin, h⟩ hnot
            simp only [hin, if_true, hrt, Bool.false_eq_true, if_false]
            apply ih (k + 1) j (by omega) (by omega) (by omega) (by omega)
            · intro t ht1 ht2
              exact hprev t (by omega) ht2
            · exact hhit

theorem writeShortFloatSource_zero (o : ShortObs)
    (hzero : o.absZero = true) (hneg : o.negative = false) :
    writeShortFloatSource o = .text (shortFormBytesList false 0 0) := by
  simp [writeShortFloatSource, hzero, hneg]

theorem writeShortFloatSource_neg_zero (o : ShortObs)
    (hzero : o.absZero = true) (hneg : o.negative = true) :
    writeShortFloatSource o = .text (shortFormBytesList true 0 0) := by
  simp [writeShortFloatSource, hzero, hneg]

theorem writeShortFloatSource_below_min (o : ShortObs)
    (hzero : o.absZero = false) (hbelow : o.belowMin = true) :
    writeShortFloatSource o = .none := by
  simp [writeShortFloatSource, hzero, hbelow]

theorem writeShortFloatSource_at_least_max (o : ShortObs)
    (hzero : o.absZero = false) (hbelow : o.belowMin = false)
    (hmax : o.atLeastMax = true) :
    writeShortFloatSource o = .none := by
  simp [writeShortFloatSource, hzero, hbelow, hmax]

theorem writeShortFloatSource_integer (o : ShortObs)
    (hzero : o.absZero = false) (hbelow : o.belowMin = false)
    (hmax : o.atLeastMax = false) (hint : o.integerMatch = true) :
    writeShortFloatSource o =
      .text (shortFormBytesList o.negative o.integerMagnitude 0) := by
  simp [writeShortFloatSource, hzero, hbelow, hmax, hint]

theorem writeShortFloatSource_search_hit (o : ShortObs) (k : Nat)
    (hzero : o.absZero = false) (hbelow : o.belowMin = false)
    (hmax : o.atLeastMax = false) (hint : o.integerMatch = false)
    (hk1 : 1 ≤ k) (hk9 : k ≤ 9)
    (hprev : ∀ j, 1 ≤ j → j < k → ¬ ShortHit o j)
    (hhit : ShortHit o k) :
    writeShortFloatSource o =
      .text (shortFormBytesList o.negative (o.candidate k).m k) := by
  unfold writeShortFloatSource
  simp only [hzero, Bool.false_eq_true, if_false, hbelow, hmax, or_self,
    if_false, hint]
  apply shortSearchAux_first_hit o 1 9 k (by decide) (by decide) hk1
    (by omega)
  · intro t ht1 ht2
    exact hprev t ht1 ht2
  · exact hhit

theorem writeShortFloatSource_no_hit (o : ShortObs)
    (hzero : o.absZero = false) (hbelow : o.belowMin = false)
    (hmax : o.atLeastMax = false) (hint : o.integerMatch = false)
    (hnone : ∀ j, 1 ≤ j → j ≤ 9 → ¬ ShortHit o j) :
    writeShortFloatSource o = .none := by
  unfold writeShortFloatSource
  simp only [hzero, Bool.false_eq_true, if_false, hbelow, hmax, or_self,
    if_false, hint]
  apply shortSearchAux_none o 1 9 (by decide) (by decide)
  intro j hj1 hj2
  exact hnone j hj1 (by omega)

/-- The supplied renderer observation matches one D1 `ShortFormPolicy`
clause. -/
def ShortObsMatches (f : Float) (o : ShortObs) : Prop :=
  (f = 0 ∧ o.absZero = true ∧ o.negative = false) ∨
  (f = -0.0 ∧ o.absZero = true ∧ o.negative = true) ∨
  (Float.isFinite f = true ∧ Float.abs f ≠ 0 ∧
    Float.lt (Float.abs f) 1e-9 = true ∧
    o.absZero = false ∧ o.belowMin = true) ∨
  (Float.isFinite f = true ∧ Float.le 1e15 (Float.abs f) = true ∧
    o.absZero = false ∧ o.belowMin = false ∧ o.atLeastMax = true) ∨
  (∃ m, Float.isFinite f = true ∧ Float.le 1e-9 (Float.abs f) = true ∧
    Float.lt (Float.abs f) 1e15 = true ∧ ShortIntegerSelected f m ∧
    o.absZero = false ∧ o.belowMin = false ∧ o.atLeastMax = false ∧
    o.integerMatch = true ∧ o.integerMagnitude = m ∧
    o.negative = decide (Float.lt f 0 = true)) ∨
  (∃ k m, Float.isFinite f = true ∧
    Float.le 1e-9 (Float.abs f) = true ∧
    Float.lt (Float.abs f) 1e15 = true ∧
    (∀ m', Float.abs f ≠ Float.ofNat m') ∧
    1 ≤ k ∧ k ≤ 9 ∧ ShortSelected f k m ∧
    (∀ j m', 1 ≤ j → j < k → ¬ ShortRoundTrips f j m') ∧
    o.absZero = false ∧ o.belowMin = false ∧ o.atLeastMax = false ∧
    o.integerMatch = false ∧
    o.negative = decide (Float.lt f 0 = true) ∧
    (o.candidate k).inRange = true ∧ (o.candidate k).roundTrips = true ∧
    (o.candidate k).m = m ∧
    (∀ j, 1 ≤ j → j < k → ¬ ShortHit o j)) ∨
  (Float.isFinite f = true ∧ Float.le 1e-9 (Float.abs f) = true ∧
    Float.lt (Float.abs f) 1e15 = true ∧
    (∀ m', Float.abs f ≠ Float.ofNat m') ∧
    (∀ k m, 1 ≤ k → k ≤ 9 → ¬ ShortRoundTrips f k m) ∧
    o.absZero = false ∧ o.belowMin = false ∧ o.atLeastMax = false ∧
    o.integerMatch = false ∧
    ∀ j, 1 ≤ j → j ≤ 9 → ¬ ShortHit o j)

theorem writeShortFloatSource_refines (r : FloatRenderers)
    (hs : ShortFormPolicy r.shortForm) (f : Float)
    (o : ShortObs) (ho : ShortObsMatches f o) :
    match r.shortForm f with
    | some bytes => writeShortFloatSource o = .text bytes.data.toList
    | none => writeShortFloatSource o = .none := by
  rcases hs with ⟨hzero, hneg, hbelow, hmax, hint, hsearch, hnone⟩
  rcases ho with
    ⟨hf0, hoz, hon⟩ | ⟨hfneg, hoz, hon⟩ | ⟨hfin, hnz, hlt, hoz, hbm⟩ |
    ⟨hfin, hmaxf, hoz, hbm, ham⟩ |
    ⟨m, hfin, hle, hlt, hintsel, hoz, hbm, ham, hintm, him, hnegf⟩ |
    ⟨k, m, hfin, hle, hlt, hnz, hk1, hk9, hsel, hprev, hoz, hbm, ham,
      him, hnegf, hin, hrt, hcm, hprevc⟩ |
    ⟨hfin, hle, hlt, hnz, hnosr, hoz, hbm, ham, him, hnoc⟩
  · subst hf0
    rw [show r.shortForm 0 = shortFormBytes false 0 0 from hzero]
    rw [writeShortFloatSource_zero o hoz hon]
    rw [shortFormBytesList_eq]
  · subst hfneg
    rw [show r.shortForm (-0.0) = shortFormBytes true 0 0 from hneg]
    rw [writeShortFloatSource_neg_zero o hoz hon]
    rw [shortFormBytesList_eq]
  · rw [show r.shortForm f = none from
      hbelow f hfin hnz hlt]
    exact writeShortFloatSource_below_min o hoz hbm
  · rw [show r.shortForm f = none from hmax f hfin hmaxf]
    exact writeShortFloatSource_at_least_max o hoz hbm ham
  · rw [show r.shortForm f =
        some (shortFormBytes (Float.lt f 0 = true) m 0) from
      hint f m hfin hle hlt hintsel]
    rw [writeShortFloatSource_integer o hoz hbm ham hintm]
    rw [hnegf, him, shortFormBytesList_eq]
  · rw [show r.shortForm f =
        some (shortFormBytes (Float.lt f 0 = true) m k) from
      hsearch f k m hfin hle hlt hnz hk1 hk9 hsel hprev]
    rw [writeShortFloatSource_search_hit o k hoz hbm ham him hk1 hk9
      hprevc ⟨hin, hrt⟩]
    rw [hnegf, hcm, shortFormBytesList_eq]
  · rw [show r.shortForm f = none from
      hnone f hfin hle hlt hnz hnosr]
    exact writeShortFloatSource_no_hit o hoz hbm ham him hnoc

/-! ## Concrete witnesses -/

private def noCandidate : Nat → CandidateObs :=
  fun _ => { inRange := false, m := 0, roundTrips := false }

private def zeroPosObs : ShortObs :=
  { negative := false, absZero := true, belowMin := false, atLeastMax := false,
    integerMatch := false, integerMagnitude := 0, candidate := noCandidate }

private def zeroNegObs : ShortObs :=
  { zeroPosObs with negative := true }

private def belowObs : ShortObs :=
  { zeroPosObs with absZero := false, belowMin := true }

private def atMaxObs : ShortObs :=
  { zeroPosObs with absZero := false, atLeastMax := true }

private def intObs : ShortObs :=
  { zeroPosObs with
    absZero := false
    integerMatch := true
    integerMagnitude := 42 }

private def hitObs : ShortObs :=
  { negative := false
    absZero := false
    belowMin := false
    atLeastMax := false
    integerMatch := false
    integerMagnitude := 0
    candidate := fun k =>
      if k = 3 then { inRange := true, m := 125, roundTrips := true }
      else { inRange := false, m := 0, roundTrips := false } }

private def noHitObs : ShortObs :=
  { zeroPosObs with absZero := false }

theorem witness_writeShortFloat_source :
    writeShortFloatSource zeroPosObs = .text (shortFormBytesList false 0 0) ∧
      writeShortFloatSource zeroNegObs = .text (shortFormBytesList true 0 0) ∧
      writeShortFloatSource belowObs = .none ∧
      writeShortFloatSource atMaxObs = .none ∧
      writeShortFloatSource intObs =
        .text (shortFormBytesList false 42 0) ∧
      writeShortFloatSource hitObs =
        .text (shortFormBytesList false 125 3) ∧
      writeShortFloatSource noHitObs = .none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact writeShortFloatSource_zero zeroPosObs rfl rfl
  · exact writeShortFloatSource_neg_zero zeroNegObs rfl rfl
  · exact writeShortFloatSource_below_min belowObs rfl rfl
  · exact writeShortFloatSource_at_least_max atMaxObs rfl rfl rfl
  · exact writeShortFloatSource_integer intObs rfl rfl rfl rfl
  · apply writeShortFloatSource_search_hit hitObs 3 rfl rfl rfl rfl
      (by decide) (by decide)
    · intro j hj1 hj2
      have hcases : j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl <;> simp [ShortHit, hitObs]
    · simp [ShortHit, hitObs]
  · exact writeShortFloatSource_no_hit noHitObs rfl rfl rfl rfl
      (by intro j hj1 hj2; simp [ShortHit, noHitObs, zeroPosObs, noCandidate])

#print axioms writeShortFloat_pin_shape
#print axioms roundToInteger_source_denotation
#print axioms roundToInteger_shift_branch
#print axioms roundToInteger_tie_branch
#print axioms roundToInteger_lib_branch
#print axioms witness_roundToInteger_source
#print axioms shortFormBytesList_eq
#print axioms shortSearchAux_none
#print axioms shortSearchAux_first_hit
#print axioms writeShortFloatSource_zero
#print axioms writeShortFloatSource_neg_zero
#print axioms writeShortFloatSource_below_min
#print axioms writeShortFloatSource_at_least_max
#print axioms writeShortFloatSource_integer
#print axioms writeShortFloatSource_search_hit
#print axioms writeShortFloatSource_no_hit
#print axioms writeShortFloatSource_refines
#print axioms witness_writeShortFloat_source

end Zjson.Theory.ZigSubset.Encoder
