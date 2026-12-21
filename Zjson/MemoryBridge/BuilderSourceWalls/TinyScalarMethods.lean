/-
Source-semantics models for the scalar tiny-builder methods on the
key-cache-paired state (`python/src/zigolean_tiny_ext.zig`):

* `Tiny.number` (`zigolean_tiny_ext.zig:417-520`): sign, integer digits,
  fraction digits, decimal exponent, overflow and exponent-width guards,
  binary64 `pow10` scaling, and the signed/unsigned/float constructor choice;
* `Tiny.literal` (`zigolean_tiny_ext.zig:390-412`): token text selection and
  matching, run-end check, cursor advance, and the true/false/null singleton
  constructor choice.

Both models are total functions over `TinyKeyClientState` and use the shared
helper predicates from `TinySourcePilot` and literal token helpers from
`TinyLiteralPilot`.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.TinySourceBoundary
import Zjson.MemoryBridge.BuilderSourceWalls.TinyHelperDenotations
import Zjson.MemoryBridge.TinyLiteralPilot
import Zjson.MemoryBridge.TinyCoreClient
import Zjson.MemoryBridge.TinySourcePilot
import Zjson.MemoryBridge.BuilderSourceContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Shared scalar helpers -/

/-- Largest unsigned 64-bit value (`std.math.maxInt(u64)`). -/
private def tinyU64Max : Nat := 2 ^ 64 - 1

/-- Largest signed 64-bit value (`std.math.maxInt(i64)`). -/
private def tinyI64Max : Nat := 2 ^ 63 - 1

/-- Magnitude of the smallest signed 64-bit value, `1 << 63`. -/
private def tinyI64Limit : Nat := 2 ^ 63

/-- Smallest signed 64-bit value (`std.math.minInt(i64)`). -/
private def tinyMinI64 : Int := -(Int.ofNat (2 ^ 63))

/-- Binary64 bit pattern of a float as an `Int`, matching the
`PyFloat_FromDouble` argument vocabulary. -/
private def tinyFloatBitsInt (f : Float) : Int := ((Float.toBits f).toNat : Int)

/-- Lift a constructor's `Except Fail` result into the source `TinyResult`
vocabulary, preserving the paired client state. -/
private def tinyKeyLiftFail (r : Except Fail ObjId × TinyKeyClientState) :
    TinyResult ObjId × TinyKeyClientState :=
  match r with
  | (.ok o, ks') => (.ok o, ks')
  | (.error f, ks') => (.error (.fail f), ks')

/-! ## `Tiny.literal` on the key-paired state -/

/-- Key-paired `Tiny.literal` (`zigolean_tiny_ext.zig:390-412`). -/
def tinyLiteralStepKey (S : Singletons) (E : Env) (ops : TinyConstructorOps S E) :
    TinyKeyClientState → TinyResult ObjId × TinyKeyClientState :=
  fun ks =>
    let st := ks.st
    let start := st.cur.i
    if start ≥ st.cur.n then
      (.error .fallback, ks)
    else
      let c0 := st.cur.bytes start
      let text := tinyLiteralTextFor c0
      let after := start + text.length
      if after > st.cur.n then
        (.error .fallback, ks)
      else if tinyMatchBytesFrom st.cur.bytes start text = false then
        (.error .fallback, ks)
      else if after < st.cur.n ∧ tinyIsRunEnd (st.cur.bytes after) = false then
        (.error .fallback, ks)
      else
        let ksPos := { ks with st := { st with cur := { st.cur with i := after } } }
        if c0 = 0x74 then
          tinyKeyLiftFail (ops.newTrue ksPos)
        else if c0 = 0x66 then
          tinyKeyLiftFail (ops.newFalse ksPos)
        else
          tinyKeyLiftFail (ops.newNone ksPos)

/-! ## `Tiny.number` on the key-paired state -/

/-- The source mantissa accumulator update for one decimal digit: the first
19 digits accumulate directly; afterwards the `u64` bound turns on the
`overflow` flag. -/
private def tinyNumberDigitAccum (mant nd dg : Nat) (overflow : Bool) :
    Nat × Bool :=
  if nd < 19 then
    (mant * 10 + dg, overflow)
  else if overflow = false then
    if (tinyU64Max - dg) / 10 < mant then
      (mant, true)
    else
      (mant * 10 + dg, false)
  else
    (mant, true)

/-- Digit loop shared by the integer and fraction parts (`isDigit` scan with
the source `u64` mantissa accumulation and `nd` counter).  Returns the final
cursor index, mantissa, digit count, overflow flag, and the number of digits
consumed. -/
private def tinyNumberDigitLoop (bytes : Nat → UInt8) (n : Nat) :
    Nat → Nat → Nat → Nat → Bool → Nat × Nat × Nat × Bool × Nat
  | 0, i, mant, nd, overflow => (i, mant, nd, overflow, 0)
  | fuel + 1, i, mant, nd, overflow =>
      if i < n ∧ tinyIsDigit (bytes i) = true then
        let dg := (bytes i).toNat - 0x30
        let step := tinyNumberDigitAccum mant nd dg overflow
        let (j, m', nd', ov', cnt) :=
          tinyNumberDigitLoop bytes n fuel (i + 1) step.1 (nd + 1) step.2
        (j, m', nd', ov', cnt + 1)
      else
        (i, mant, nd, overflow, 0)

/-- Exponent-digit loop (`zigolean_tiny_ext.zig:481-492`): exponent accumulates
while below `100000`, and later digits set `exp_big` without changing `e`. -/
private def tinyNumberExpLoop (bytes : Nat → UInt8) (n : Nat) :
    Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, i, e, big => (i, e, big)
  | fuel + 1, i, e, big =>
      if i < n ∧ tinyIsDigit (bytes i) = true then
        let dg := (bytes i).toNat - 0x30
        if e < 100000 then
          tinyNumberExpLoop bytes n fuel (i + 1) (e * 10 + dg) big
        else
          tinyNumberExpLoop bytes n fuel (i + 1) e true
      else
        (i, e, big)

/-- Final number phase: run-end check, cursor advance, and constructor choice
(`zigolean_tiny_ext.zig:494-519`). -/
private def tinyNumberFinish
    (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (ks : TinyKeyClientState) (neg : Bool) (i mant nd frac : Nat)
    (overflow : Bool) (exp : Int) (expBig isFloat : Bool) :
    TinyResult ObjId × TinyKeyClientState :=
  let st := ks.st
  let d := st.cur.bytes
  let n := st.cur.n
  if i < n ∧ tinyIsRunEnd (d i) = false then
    (.error .fallback, ks)
  else
    let ksPos := { ks with st := { st with cur := { st.cur with i := i } } }
    if isFloat then
      let e10 : Int := exp - Int.ofNat frac
      if overflow = false ∧ expBig = false ∧ nd ≤ 15 ∧
          (-22 : Int) ≤ e10 ∧ e10 ≤ (22 : Int) then
        let v0 : Float := Float.ofNat mant
        let vOpt : Option Float :=
          if e10 > 0 then
            (tinyPow10At e10.toNat).map (fun p => Float.mul v0 p)
          else if e10 < 0 then
            (tinyPow10At (-e10).toNat).map (fun p => Float.div v0 p)
          else
            some v0
        match vOpt with
        | some v =>
            let v' : Float := if neg then -v else v
            tinyKeyLiftFail (ops.newFloat ksPos (tinyFloatBitsInt v'))
        | none => (.error .fallback, ksPos)
      else
        (.error .fallback, ksPos)
    else if overflow then
      (.error .fallback, ksPos)
    else if neg then
      if tinyI64Limit < mant then
        (.error .fallback, ksPos)
      else if mant = tinyI64Limit then
        tinyKeyLiftFail (ops.newSigned ksPos tinyMinI64)
      else
        tinyKeyLiftFail (ops.newSigned ksPos (-(Int.ofNat mant)))
    else if mant ≤ tinyI64Max then
      tinyKeyLiftFail (ops.newSigned ksPos (Int.ofNat mant))
    else
      tinyKeyLiftFail (ops.newUnsigned ksPos mant)

/-- Exponent phase (`zigolean_tiny_ext.zig:477-493`). -/
private def tinyNumberExpPhase
    (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (ks : TinyKeyClientState) (neg : Bool) (i mant nd frac : Nat)
    (overflow isFloat : Bool) :
    TinyResult ObjId × TinyKeyClientState :=
  let st := ks.st
  let d := st.cur.bytes
  let n := st.cur.n
  if i < n ∧ (d i = 0x65 ∨ d i = 0x45) then
    let i1 := i + 1
    let signIdx : Int × Nat :=
      if i1 < n ∧ (d i1 = 0x2B ∨ d i1 = 0x2D) then
        ((if d i1 = 0x2D then (-1 : Int) else (1 : Int)), i1 + 1)
      else
        ((1 : Int), i1)
    let esign := signIdx.1
    let i2 := signIdx.2
    if i2 ≥ n ∨ tinyIsDigit (d i2) = false then
      (.error .fallback, ks)
    else
      let (j, e, big) := tinyNumberExpLoop d n (n - i2) i2 0 false
      tinyNumberFinish S E ops ks neg j mant nd frac overflow
        (esign * Int.ofNat e) big true
  else
    tinyNumberFinish S E ops ks neg i mant nd frac overflow 0 false isFloat

/-- Fraction phase (`zigolean_tiny_ext.zig:454-475`). -/
private def tinyNumberFracPhase
    (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (ks : TinyKeyClientState) (neg : Bool) (i mant nd : Nat)
    (overflow : Bool) (frac : Nat) :
    TinyResult ObjId × TinyKeyClientState :=
  let st := ks.st
  let d := st.cur.bytes
  let n := st.cur.n
  if i < n ∧ d i = 0x2E then
    let i1 := i + 1
    if i1 ≥ n ∨ tinyIsDigit (d i1) = false then
      (.error .fallback, ks)
    else
      let (j, m', nd', ov', cnt) :=
        tinyNumberDigitLoop d n (n - i1) i1 mant nd overflow
      tinyNumberExpPhase S E ops ks neg j m' nd' (frac + cnt) ov' true
  else
    tinyNumberExpPhase S E ops ks neg i mant nd frac overflow false

/-- Integer part phase (`zigolean_tiny_ext.zig:433-452`). -/
private def tinyNumberIntPhase
    (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (ks : TinyKeyClientState) (neg : Bool) (i : Nat) :
    TinyResult ObjId × TinyKeyClientState :=
  let st := ks.st
  let d := st.cur.bytes
  let n := st.cur.n
  if i ≥ n then
    (.error .fallback, ks)
  else
    let c0 := d i
    if c0 = 0x30 then
      tinyNumberFracPhase S E ops ks neg (i + 1) 0 1 false 0
    else if 0x31 ≤ c0 ∧ c0 ≤ 0x39 then
      let (j, m, nd, ov, _) :=
        tinyNumberDigitLoop d n (n - i) i 0 0 false
      tinyNumberFracPhase S E ops ks neg j m nd ov 0
    else
      (.error .fallback, ks)

/-- Key-paired `Tiny.number` (`zigolean_tiny_ext.zig:417-520`). -/
def tinyNumberStep (S : Singletons) (E : Env) (ops : TinyConstructorOps S E) :
    TinyKeyClientState → TinyResult ObjId × TinyKeyClientState :=
  fun ks =>
    let st := ks.st
    let d := st.cur.bytes
    let n := st.cur.n
    let start := st.cur.i
    if start ≥ n then
      (.error .fallback, ks)
    else
      let neg := d start = 0x2D
      let i0 := if neg then start + 1 else start
      if i0 ≥ n then
        (.error .fallback, ks)
      else
        tinyNumberIntPhase S E ops ks neg i0

/-! ## Scalar model and postcondition helpers -/

private theorem tinyKeyCursorInvariant {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (h : TinyKeyInvariant S m0 ks) {i' : Nat}
    (hi : i' ≤ ks.st.cur.n) :
    TinyKeyInvariant S m0
      { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } } := by
  refine ⟨h.tiny.cursorPos hi, ?_, ?_⟩
  · exact h.cache
  · intro x
    exact h.combined x

private theorem tinyResidual_le_owned {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hkey : TinyKeyInvariant S m0 ks)
    (hitems0 : ks.st.items = []) (x : ObjId) :
    ks.kc.ids.occurs x ≤ ks.st.inv.owned.occurs x := by
  have hc := hkey.combined x
  have hz : (slotIds ks.st.items).occurs x = 0 := by
    rw [hitems0]
    rfl
  rw [hz, Nat.zero_add] at hc
  exact hc

private theorem mem_of_occurs_pos {l : List ObjId} {o : ObjId}
    (h : 0 < l.occurs o) : o ∈ l := by
  by_cases hmem : o ∈ l
  · exact hmem
  · have hz : l.occurs o = 0 := List.occurs_eq_zero_of_not_mem hmem
    omega

private theorem errRefs_eq_nil_of_err_none {s : Invocation}
    (h : s.err = none) : s.errRefs = [] := by
  unfold Invocation.errRefs
  simp [h]

private theorem tinyOkPost_of_frame {S : Singletons} {m0 : Mem}
    {ks ksPos ks' : TinyKeyClientState} {o : ObjId} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hframe : TinyConstructorOkFrame S m0 ksPos ks' o)
    (herr' : ks'.st.inv.err = none) :
    TinyMethodOkPost S m0 ks o ks' := by
  rcases hframe with ⟨hkeyFrame, hitemsEq, hownRes⟩
  rcases hkeyFrame with ⟨hinv', hmem', hdoc', hcur', hcodes', hkc'⟩
  rcases hownRes with ⟨hmulti', hoccO, hoccN⟩
  have hmem : ks'.st.mem = ks.st.mem := by simpa [hpos] using hmem'
  have hdoc : ks'.st.doc = ks.st.doc := by simpa [hpos] using hdoc'
  have hcurKey : ks'.st.cur = { ks.st.cur with i := i' } := by
    simpa [hpos] using hcur'
  have hcurN : ks'.st.cur.n = ks.st.cur.n := by simp [hcurKey]
  have hcurB : ks'.st.cur.bytes = ks.st.cur.bytes := by simp [hcurKey]
  have hitems : ks'.st.items = [] := by
    simpa [hpos, hitems0] using hitemsEq
  have hcodes : ks'.st.codes = ks.st.codes := by simpa [hpos] using hcodes'
  have hcurI : ks'.st.cur.i = i' := by simp [hcurKey]
  have hinvPos : ksPos.st.inv = ks.st.inv := by simp [hpos]
  have hkcPos : ksPos.kc = ks.kc := by simp [hpos]
  have hkc'p : ks'.kc = ks.kc := by simpa [hkcPos] using hkc'
  have hownOccO : ks'.st.inv.owned.occurs o =
      ks.st.inv.owned.occurs o + 1 := by
    simpa [hinvPos] using hoccO
  have hownOccN : ∀ x, x ≠ o →
      ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x := by
    intro x hx
    simpa [hinvPos] using hoccN x hx
  have hmemOwn : o ∈ ks'.st.inv.owned := by
    apply mem_of_occurs_pos
    rw [hownOccO]
    omega
  have hrefs : ks'.st.inv.errRefs = [] := errRefs_eq_nil_of_err_none herr'
  have hres : ∀ x, tinyResidualOwned ks' x =
      tinyResidualOwned ks x + (if x = o then 1 else 0) := by
    intro x
    have hle := tinyResidual_le_owned hkey hitems0 x
    by_cases hx : x = o
    · subst x
      rw [if_pos rfl]
      simp only [tinyResidualOwned, hownOccO, hkc'p]
      omega
    · have hN := hownOccN x hx
      simp [tinyResidualOwned, hN, hkc'p, if_neg hx]
  refine ⟨hinv', hmem, hdoc, hcurN, hcurB, hitems, hcodes, herr',
    hmemOwn, ?_, ?_, ?_, hres⟩
  · rw [hrefs]
    simp
  · rw [hcurI]
    exact hadv
  · rw [hcurI, hcurN]
    exact hi_le

private theorem tinyRetainPost {S : Singletons} {m0 : Mem}
    {ks ks' : TinyKeyClientState} {o : ObjId}
    (hkeyFrame : TinyKeyFrame S m0 ks ks')
    (hks' : ks' = { ks with st := { ks.st with inv := ks.st.inv.retainCachedModel o } })
    (hlive : ks.st.inv.heap.live o = true) :
    TinyConstructorOkFrame S m0 ks ks' o := by
  refine ⟨hkeyFrame, ?_, ?_⟩
  · simp [hks']
  · refine ⟨hkeyFrame.1.tiny.multiSafe, ?_, ?_⟩
    · simpa [hks'] using retainCachedModel_owned_occurs_all
        (s := ks.st.inv) (k := o) hlive o
    · intro x hx
      simpa [hks', hx] using retainCachedModel_owned_occurs_all
        (s := ks.st.inv) (k := o) hlive x

private theorem tinyRetainedOkPost {S : Singletons} {m0 : Mem}
    {ks ksPos ks' : TinyKeyClientState} {o : ObjId} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (herrPos : ksPos.st.inv.err = none)
    (hframe : TinyKeyFrame S m0 ksPos ks')
    (hks' : ks' = { ksPos with st := { ksPos.st with inv := ksPos.st.inv.retainCachedModel o } })
    (hlive : ksPos.st.inv.heap.live o = true) :
    TinyMethodOkPost S m0 ks o ks' := by
  have hconstr : TinyConstructorOkFrame S m0 ksPos ks' o :=
    tinyRetainPost hframe hks' hlive
  have herr' : ks'.st.inv.err = none := by
    simp [hks', retainCachedModel_err, herrPos]
  exact tinyOkPost_of_frame hkey hpos hadv hi_le hitems0 hconstr herr'

private theorem tinySameFallbackErrPost {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hkey : TinyKeyInvariant S m0 ks)
    (hherr : ks.st.inv.err = none) (hitems0 : ks.st.items = []) :
    TinyMethodErrPost S m0 ks .fallback ks := by
  have hrefs : ks.st.inv.errRefs = [] := errRefs_eq_nil_of_err_none hherr
  refine ⟨hkey, rfl, rfl, rfl, rfl, hitems0, rfl, ?_, ?_, Or.inl rfl⟩
  · intro x
    rfl
  · exact hrefs

private theorem tinyCursorFallbackErrPost {S : Singletons} {m0 : Mem}
    {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hksPos : ksPos =
      { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hkey : TinyKeyInvariant S m0 ks) (hherr : ks.st.inv.err = none)
    (hitems0 : ks.st.items = []) (hi : i' ≤ ks.st.cur.n) :
    TinyMethodErrPost S m0 ks .fallback ksPos := by
  have hkeyPos : TinyKeyInvariant S m0 ksPos := by
    simpa [hksPos] using tinyKeyCursorInvariant hkey hi
  have hmem : ksPos.st.mem = ks.st.mem := by simp [hksPos]
  have hdoc : ksPos.st.doc = ks.st.doc := by simp [hksPos]
  have hcurN : ksPos.st.cur.n = ks.st.cur.n := by simp [hksPos]
  have hcurB : ksPos.st.cur.bytes = ks.st.cur.bytes := by simp [hksPos]
  have hitems : ksPos.st.items = [] := by simpa [hksPos] using hitems0
  have hcodes : ksPos.st.codes = ks.st.codes := by simp [hksPos]
  have hres : ∀ x, tinyResidualOwned ksPos x = tinyResidualOwned ks x := by
    intro x
    simp [tinyResidualOwned, hksPos]
  have herrRefs : ksPos.st.inv.errRefs = [] := by
    simpa [hksPos] using errRefs_eq_nil_of_err_none hherr
  refine ⟨hkeyPos, hmem, hdoc, hcurN, hcurB, hitems, hcodes, hres, ?_, Or.inl rfl⟩
  exact herrRefs

private theorem tinyFallbackResult_post {S : Singletons} {m0 : Mem}
    {ks ks' : TinyKeyClientState}
    (h : TinyMethodErrPost S m0 ks .fallback ks') :
    let out : TinyResult ObjId × TinyKeyClientState := (.error .fallback, ks')
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro o ho
    cases ho
  · intro e he
    have heq : e = .fallback := by
      injection he with hinj
      exact hinj.symm
    rw [heq]
    exact h

private theorem tinyKeyLift_post {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} {f : Except Fail ObjId × TinyKeyClientState}
    (hOk : ∀ k ks', f = (.ok k, ks') → TinyMethodOkPost S m0 ks k ks')
    (hErr : ∀ ferr ks', f = (.error ferr, ks') →
      TinyMethodErrPost S m0 ks (.fail ferr) ks') :
    let out := tinyKeyLiftFail f
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  rcases f with ⟨r, ks'⟩
  cases r with
  | ok k =>
      dsimp only [tinyKeyLiftFail]
      constructor
      · intro o he
        injection he with h
        rw [← h]
        exact hOk k ks' rfl
      · intro e he
        cases he
  | error ferr =>
      dsimp only [tinyKeyLiftFail]
      constructor
      · intro o he
        cases he
      · intro e he
        injection he with h
        have heq : e = .fail ferr := h.symm
        rw [heq]
        exact hErr ferr ks' rfl

private theorem newSignedDenotes_err {E : Env} {s t : Invocation} {v : Int}
    {r : ApiResult} {k : ObjId} (hden : newSignedDenotes E s v r t)
    (hr : r = .newRef k) : t.err = s.err := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, hpe⟩
  · unfold longFromLongLong at hok
    dsimp only at hok
    rcases hok.1 with ⟨o, -, -, -, -, ht⟩
    rw [ht]
    rfl
  · unfold longFromLongLong at hpe
    dsimp only at hpe
    rw [hr] at hpe
    cases hpe.1

private theorem newUnsignedDenotes_err {E : Env} {s t : Invocation} {v : Int}
    {r : ApiResult} {k : ObjId} (hden : newUnsignedDenotes E s v r t)
    (hr : r = .newRef k) : t.err = s.err := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, hpe⟩
  · unfold longFromUnsigned at hok
    dsimp only at hok
    rcases hok.1 with ⟨o, -, -, -, -, ht⟩
    rw [ht]
    rfl
  · unfold longFromUnsigned at hpe
    dsimp only at hpe
    rw [hr] at hpe
    cases hpe.1

private theorem newFloatDenotes_err {E : Env} {s t : Invocation} {v : Int}
    {r : ApiResult} {k : ObjId} (hden : newFloatDenotes E s v r t)
    (hr : r = .newRef k) : t.err = s.err := by
  rcases hden with ⟨out, hok⟩ | ⟨out, e, hpe⟩
  · unfold floatFromDouble at hok
    dsimp only at hok
    rcases hok.1 with ⟨o, -, -, -, -, ht⟩
    rw [ht]
    rfl
  · unfold floatFromDouble at hpe
    dsimp only at hpe
    rw [hr] at hpe
    cases hpe.1

private theorem tinyErrPost_of_frame {S : Singletons} {m0 : Mem}
    {ks ksPos ks' : TinyKeyClientState} {i' : Nat} {e : TinySourceError}
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hframe : TinyConstructorErrFrame S m0 ksPos ks')
    (hitems0 : ks.st.items = [])
    (hownEq : ∀ x, ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x)
    (herrRefs : ks'.st.inv.errRefs = [])
    (he : e = .fallback ∨ ∃ f, e = .fail f) :
    TinyMethodErrPost S m0 ks e ks' := by
  rcases hframe with ⟨hkeyFrame, hitemsEq⟩
  rcases hkeyFrame with ⟨hinv', hmem', hdoc', hcur', hcodes', hkc'⟩
  have hmem : ks'.st.mem = ks.st.mem := by simpa [hpos] using hmem'
  have hdoc : ks'.st.doc = ks.st.doc := by simpa [hpos] using hdoc'
  have hcurKey : ks'.st.cur = { ks.st.cur with i := i' } := by
    simpa [hpos] using hcur'
  have hcurN : ks'.st.cur.n = ks.st.cur.n := by simp [hcurKey]
  have hcurB : ks'.st.cur.bytes = ks.st.cur.bytes := by simp [hcurKey]
  have hitems : ks'.st.items = [] := by
    simpa [hpos, hitems0] using hitemsEq
  have hcodes : ks'.st.codes = ks.st.codes := by simpa [hpos] using hcodes'
  have hkcPos : ksPos.kc = ks.kc := by simp [hpos]
  have hkc'p : ks'.kc = ks.kc := by simpa [hkcPos] using hkc'
  have hkcEq : ∀ x, ks'.kc.ids.occurs x = ks.kc.ids.occurs x := by
    intro x
    simp [hkc'p]
  have hres : ∀ x, tinyResidualOwned ks' x = tinyResidualOwned ks x := by
    intro x
    simp [tinyResidualOwned, hownEq x, hkcEq x]
  refine ⟨hinv', hmem, hdoc, hcurN, hcurB, hitems, hcodes, hres, ?_, he⟩
  exact herrRefs

private theorem tinySignedCall_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hkeyPos : TinyKeyInvariant S m0 ksPos)
    (herrPos : ksPos.st.inv.err = none) (v : Int) :
    let r := ops.newSigned ksPos v
    (∀ k ks', r = (.ok k, ks') → TinyMethodOkPost S m0 ks k ks') ∧
    (∀ f ks', r = (.error f, ks') → TinyMethodErrPost S m0 ks (.fail f) ks') := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k ks' heq
    obtain ⟨hconstr, hden⟩ := hspec.newSigned_ok hkeyPos heq
    have herrEq : ks'.st.inv.err = ksPos.st.inv.err :=
      newSignedDenotes_err hden (k := k) rfl
    have herr' : ks'.st.inv.err = none := by
      rw [herrEq]
      exact herrPos
    exact tinyOkPost_of_frame hkey hpos hadv hi_le hitems0 hconstr herr'
  · intro f ks' heq
    obtain ⟨-, hframe, out, err, hpe⟩ := hspec.newSigned_err hkeyPos heq
    unfold longFromLongLong at hpe
    dsimp only at hpe
    have ht : ks'.st.inv = ksPos.st.inv.raise ⟨.memory, "long", none, none⟩ :=
      hpe.2.2.2
    have hposInv : ksPos.st.inv = ks.st.inv := by simp [hpos]
    have hownList : ks'.st.inv.owned = ks.st.inv.owned := by
      simp [ht, Invocation.raise, hposInv]
    have hownEq : ∀ x, ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x := by
      intro x
      simp [hownList]
    have herrRefs : ks'.st.inv.errRefs = [] := by
      simp [ht, Invocation.errRefs, Invocation.raise]
    exact tinyErrPost_of_frame hpos hframe hitems0 hownEq herrRefs
      (Or.inr ⟨f, rfl⟩)

private theorem tinyUnsignedCall_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hkeyPos : TinyKeyInvariant S m0 ksPos)
    (herrPos : ksPos.st.inv.err = none) (v : Nat) :
    let r := ops.newUnsigned ksPos v
    (∀ k ks', r = (.ok k, ks') → TinyMethodOkPost S m0 ks k ks') ∧
    (∀ f ks', r = (.error f, ks') → TinyMethodErrPost S m0 ks (.fail f) ks') := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k ks' heq
    obtain ⟨hconstr, hden⟩ := hspec.newUnsigned_ok hkeyPos heq
    have herrEq : ks'.st.inv.err = ksPos.st.inv.err :=
      newUnsignedDenotes_err hden (k := k) rfl
    have herr' : ks'.st.inv.err = none := by
      rw [herrEq]
      exact herrPos
    exact tinyOkPost_of_frame hkey hpos hadv hi_le hitems0 hconstr herr'
  · intro f ks' heq
    obtain ⟨-, hframe, out, err, hpe⟩ := hspec.newUnsigned_err hkeyPos heq
    unfold longFromUnsigned at hpe
    dsimp only at hpe
    have ht : ks'.st.inv = ksPos.st.inv.raise ⟨.memory, "long", none, none⟩ :=
      hpe.2.2.2
    have hposInv : ksPos.st.inv = ks.st.inv := by simp [hpos]
    have hownList : ks'.st.inv.owned = ks.st.inv.owned := by
      simp [ht, Invocation.raise, hposInv]
    have hownEq : ∀ x, ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x := by
      intro x
      simp [hownList]
    have herrRefs : ks'.st.inv.errRefs = [] := by
      simp [ht, Invocation.errRefs, Invocation.raise]
    exact tinyErrPost_of_frame hpos hframe hitems0 hownEq herrRefs
      (Or.inr ⟨f, rfl⟩)

private theorem tinyFloatCall_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hkeyPos : TinyKeyInvariant S m0 ksPos)
    (herrPos : ksPos.st.inv.err = none) (bits : Int) :
    let r := ops.newFloat ksPos bits
    (∀ k ks', r = (.ok k, ks') → TinyMethodOkPost S m0 ks k ks') ∧
    (∀ f ks', r = (.error f, ks') → TinyMethodErrPost S m0 ks (.fail f) ks') := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro k ks' heq
    obtain ⟨hconstr, hden⟩ := hspec.newFloat_ok hkeyPos heq
    have herrEq : ks'.st.inv.err = ksPos.st.inv.err :=
      newFloatDenotes_err hden (k := k) rfl
    have herr' : ks'.st.inv.err = none := by
      rw [herrEq]
      exact herrPos
    exact tinyOkPost_of_frame hkey hpos hadv hi_le hitems0 hconstr herr'
  · intro f ks' heq
    obtain ⟨-, hframe, out, err, hpe⟩ := hspec.newFloat_err hkeyPos heq
    unfold floatFromDouble at hpe
    dsimp only at hpe
    have ht : ks'.st.inv = ksPos.st.inv.raise ⟨.memory, "float", none, none⟩ :=
      hpe.2.2.2
    have hposInv : ksPos.st.inv = ks.st.inv := by simp [hpos]
    have hownList : ks'.st.inv.owned = ks.st.inv.owned := by
      simp [ht, Invocation.raise, hposInv]
    have hownEq : ∀ x, ks'.st.inv.owned.occurs x = ks.st.inv.owned.occurs x := by
      intro x
      simp [hownList]
    have herrRefs : ks'.st.inv.errRefs = [] := by
      simp [ht, Invocation.errRefs, Invocation.raise]
    exact tinyErrPost_of_frame hpos hframe hitems0 hownEq herrRefs
      (Or.inr ⟨f, rfl⟩)

private theorem tinySignedLift_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hkeyPos : TinyKeyInvariant S m0 ksPos)
    (herrPos : ksPos.st.inv.err = none) (v : Int) :
    let out := tinyKeyLiftFail (ops.newSigned ksPos v)
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  dsimp only
  refine tinyKeyLift_post (S := S) (m0 := m0) (ks := ks)
    (f := ops.newSigned ksPos v) ?_ ?_
  · intro k ks' heq
    exact (tinySignedCall_contract hspec hkey hpos hadv hi_le hitems0
      hkeyPos herrPos v).1 k ks' heq
  · intro f ks' heq
    exact (tinySignedCall_contract hspec hkey hpos hadv hi_le hitems0
      hkeyPos herrPos v).2 f ks' heq

private theorem tinyUnsignedLift_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hkeyPos : TinyKeyInvariant S m0 ksPos)
    (herrPos : ksPos.st.inv.err = none) (v : Nat) :
    let out := tinyKeyLiftFail (ops.newUnsigned ksPos v)
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  dsimp only
  refine tinyKeyLift_post (S := S) (m0 := m0) (ks := ks)
    (f := ops.newUnsigned ksPos v) ?_ ?_
  · intro k ks' heq
    exact (tinyUnsignedCall_contract hspec hkey hpos hadv hi_le hitems0
      hkeyPos herrPos v).1 k ks' heq
  · intro f ks' heq
    exact (tinyUnsignedCall_contract hspec hkey hpos hadv hi_le hitems0
      hkeyPos herrPos v).2 f ks' heq

private theorem tinyFloatLift_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hkeyPos : TinyKeyInvariant S m0 ksPos)
    (herrPos : ksPos.st.inv.err = none) (bits : Int) :
    let out := tinyKeyLiftFail (ops.newFloat ksPos bits)
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  dsimp only
  refine tinyKeyLift_post (S := S) (m0 := m0) (ks := ks)
    (f := ops.newFloat ksPos bits) ?_ ?_
  · intro k ks' heq
    exact (tinyFloatCall_contract hspec hkey hpos hadv hi_le hitems0
      hkeyPos herrPos bits).1 k ks' heq
  · intro f ks' heq
    exact (tinyFloatCall_contract hspec hkey hpos hadv hi_le hitems0
      hkeyPos herrPos bits).2 f ks' heq

private theorem tinyNumberFloatChoice_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ksPos : TinyKeyClientState} {i' : Nat}
    (hkey : TinyKeyInvariant S m0 ks)
    (hpos : ksPos = { ks with st := { ks.st with cur := { ks.st.cur with i := i' } } })
    (hadv : ks.st.cur.i < i') (hi_le : i' ≤ ks.st.cur.n)
    (hitems0 : ks.st.items = [])
    (hkeyPos : TinyKeyInvariant S m0 ksPos)
    (herrPos : ksPos.st.inv.err = none)
    (neg : Bool) (vOpt : Option Float) :
    let out := match vOpt with
      | some v =>
          tinyKeyLiftFail (ops.newFloat ksPos
            (tinyFloatBitsInt (if neg then -v else v)))
      | none => (.error .fallback, ksPos)
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  dsimp only
  cases vOpt with
  | none =>
      dsimp only
      have hherr : ks.st.inv.err = none := by simpa [hpos] using herrPos
      exact tinyFallbackResult_post
        (tinyCursorFallbackErrPost hpos hkey hherr hitems0 hi_le)
  | some v =>
      dsimp only
      exact tinyFloatLift_contract hspec hkey hpos hadv hi_le hitems0
        hkeyPos herrPos (tinyFloatBitsInt (if neg then -v else v))

private theorem tinyNumberDigitLoop_le (bytes : Nat → UInt8) (n : Nat) :
    ∀ fuel i mant nd ov, i ≤ n →
      let r := tinyNumberDigitLoop bytes n fuel i mant nd ov
      i ≤ r.1 ∧ r.1 ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov hi
      simp [tinyNumberDigitLoop]
      exact hi
  | succ fuel ih =>
      intro i mant nd ov hi
      by_cases h : i < n ∧ tinyIsDigit (bytes i) = true
      · have hle : i + 1 ≤ n := by omega
        have hrec := ih (i + 1)
          (tinyNumberDigitAccum mant nd ((bytes i).toNat - 0x30) ov).1
          (nd + 1)
          (tinyNumberDigitAccum mant nd ((bytes i).toNat - 0x30) ov).2
          hle
        dsimp only at hrec
        simp only [tinyNumberDigitLoop]
        rw [if_pos h]
        exact ⟨by omega, hrec.2⟩
      · simp [tinyNumberDigitLoop, h]
        exact hi

private theorem tinyNumberDigitLoop_advance (bytes : Nat → UInt8) (n : Nat) :
    ∀ fuel i mant nd ov, 0 < fuel → i < n → tinyIsDigit (bytes i) = true →
      i + 1 ≤ (tinyNumberDigitLoop bytes n fuel i mant nd ov).1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro i mant nd ov h0 hi hd
      omega
  | succ fuel ih =>
      intro i mant nd ov h0 hi hd
      have hle : i + 1 ≤ n := by omega
      have hbounds := tinyNumberDigitLoop_le bytes n fuel (i + 1)
        (tinyNumberDigitAccum mant nd ((bytes i).toNat - 0x30) ov).1
        (nd + 1)
        (tinyNumberDigitAccum mant nd ((bytes i).toNat - 0x30) ov).2
        hle
      dsimp only at hbounds
      have hcond : i < n ∧ tinyIsDigit (bytes i) = true := ⟨hi, hd⟩
      simp only [tinyNumberDigitLoop, hcond, reduceIte]
      exact hbounds.1

private theorem tinyNumberExpLoop_le (bytes : Nat → UInt8) (n : Nat) :
    ∀ fuel i e big, i ≤ n →
      let r := tinyNumberExpLoop bytes n fuel i e big
      i ≤ r.1 ∧ r.1 ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
      intro i e big hi
      simp [tinyNumberExpLoop]
      exact hi
  | succ fuel ih =>
      intro i e big hi
      by_cases h : i < n ∧ tinyIsDigit (bytes i) = true
      · have hle : i + 1 ≤ n := by omega
        simp only [tinyNumberExpLoop]
        rw [if_pos h]
        by_cases he : e < 100000
        · rw [if_pos he]
          have hrec := ih (i + 1)
            (e * 10 + ((bytes i).toNat - 0x30)) big hle
          dsimp only at hrec
          exact ⟨by omega, hrec.2⟩
        · rw [if_neg he]
          have hrec := ih (i + 1) e true hle
          dsimp only at hrec
          exact ⟨by omega, hrec.2⟩
      · simp [tinyNumberExpLoop, h]
        exact hi

private theorem tinyIsDigit_of_bounds {c : UInt8}
    (hlo : (0x30 : UInt8) ≤ c) (hhi : c ≤ (0x39 : UInt8)) :
    tinyIsDigit c = true := by
  unfold tinyIsDigit
  have h1 : decide ((0x30 : UInt8) ≤ c) = true := decide_eq_true_eq.mpr hlo
  have h2 : decide (c ≤ (0x39 : UInt8)) = true := decide_eq_true_eq.mpr hhi
  simp [h1, h2]

private theorem tinyNumberFinish_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ks) (hherr : ks.st.inv.err = none)
    (hitems0 : ks.st.items = [])
    (neg : Bool) (i mant nd frac : Nat) (overflow : Bool) (exp : Int)
    (expBig isFloat : Bool)
    (hi_le : i ≤ ks.st.cur.n) (hadv : ks.st.cur.i < i) :
    let out := tinyNumberFinish S E ops ks neg i mant nd frac overflow exp expBig isFloat
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  unfold tinyNumberFinish
  dsimp only
  by_cases hrun : i < ks.st.cur.n ∧
      tinyIsRunEnd (ks.st.cur.bytes i) = false
  · rw [if_pos hrun]
    exact tinyFallbackResult_post (tinySameFallbackErrPost hkey hherr hitems0)
  · rw [if_neg hrun]
    generalize hksPos0 :
      ({ ks with st := { ks.st with cur := { ks.st.cur with i := i } } }) = ksPos
    have hksPos : ksPos =
        { ks with st := { ks.st with cur := { ks.st.cur with i := i } } } :=
      hksPos0.symm
    have hfallback : TinyMethodErrPost S m0 ks .fallback ksPos :=
      tinyCursorFallbackErrPost hksPos hkey hherr hitems0 hi_le
    have hkeyPos : TinyKeyInvariant S m0 ksPos := by
      simpa [hksPos] using tinyKeyCursorInvariant hkey hi_le
    have herrPos : ksPos.st.inv.err = none := by
      simpa [hksPos] using hherr
    by_cases hfloat : isFloat = true
    · rw [if_pos hfloat]
      generalize he10 : exp - Int.ofNat frac = e10
      by_cases hcond : overflow = false ∧ expBig = false ∧ nd ≤ 15 ∧
          (-22 : Int) ≤ e10 ∧ e10 ≤ (22 : Int)
      · rw [if_pos hcond]
        have hchoice := tinyNumberFloatChoice_contract hspec hkey hksPos hadv hi_le
          hitems0 hkeyPos herrPos neg
          (if e10 > 0 then
            (tinyPow10At e10.toNat).map (fun p => Float.mul (Float.ofNat mant) p)
          else if e10 < 0 then
            (tinyPow10At (-e10).toNat).map (fun p => Float.div (Float.ofNat mant) p)
          else some (Float.ofNat mant))
        exact hchoice
      · rw [if_neg hcond]
        exact tinyFallbackResult_post hfallback
    · rw [if_neg hfloat]
      by_cases hover : overflow = true
      · rw [if_pos hover]
        exact tinyFallbackResult_post hfallback
      · rw [if_neg hover]
        by_cases hneg : neg = true
        · rw [if_pos hneg]
          by_cases hbig : tinyI64Limit < mant
          · rw [if_pos hbig]
            exact tinyFallbackResult_post hfallback
          · rw [if_neg hbig]
            by_cases heq : mant = tinyI64Limit
            · rw [if_pos heq]
              exact tinySignedLift_contract hspec hkey hksPos hadv hi_le
                hitems0 hkeyPos herrPos tinyMinI64
            · rw [if_neg heq]
              exact tinySignedLift_contract hspec hkey hksPos hadv hi_le
                hitems0 hkeyPos herrPos (-(Int.ofNat mant))
        · rw [if_neg hneg]
          by_cases hle : mant ≤ tinyI64Max
          · rw [if_pos hle]
            exact tinySignedLift_contract hspec hkey hksPos hadv hi_le
              hitems0 hkeyPos herrPos (Int.ofNat mant)
          · rw [if_neg hle]
            exact tinyUnsignedLift_contract hspec hkey hksPos hadv hi_le
              hitems0 hkeyPos herrPos mant

private theorem tinyNumberExpPhase_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ks) (hherr : ks.st.inv.err = none)
    (hitems0 : ks.st.items = [])
    (neg : Bool) (i mant nd frac : Nat) (overflow isFloat : Bool)
    (hi_le : i ≤ ks.st.cur.n) (hstart : ks.st.cur.i < i) :
    let out := tinyNumberExpPhase S E ops ks neg i mant nd frac overflow isFloat
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  unfold tinyNumberExpPhase
  dsimp only
  by_cases hexp : i < ks.st.cur.n ∧
      (ks.st.cur.bytes i = 0x65 ∨ ks.st.cur.bytes i = 0x45)
  · rw [if_pos hexp]
    have hlt_n : i < ks.st.cur.n := hexp.1
    generalize hi1_0 : i + 1 = i1
    have hi1 : i1 = i + 1 := hi1_0.symm
    generalize hsignIdx0 : (if i1 < ks.st.cur.n ∧
          (ks.st.cur.bytes i1 = 0x2B ∨ ks.st.cur.bytes i1 = 0x2D) then
        ((if ks.st.cur.bytes i1 = 0x2D then (-1 : Int) else (1 : Int)), i1 + 1)
       else ((1 : Int), i1)) = signIdx
    have hsignIdx : signIdx = (if i1 < ks.st.cur.n ∧
          (ks.st.cur.bytes i1 = 0x2B ∨ ks.st.cur.bytes i1 = 0x2D) then
        ((if ks.st.cur.bytes i1 = 0x2D then (-1 : Int) else (1 : Int)), i1 + 1)
       else ((1 : Int), i1)) := hsignIdx0.symm
    generalize hesign0 : signIdx.1 = esign
    have hesign : esign = signIdx.1 := hesign0.symm
    generalize hi2_0 : signIdx.2 = i2
    have hi2 : i2 = signIdx.2 := hi2_0.symm
    have hi2_props : i2 ≤ ks.st.cur.n ∧ i < i2 := by
      have hsignVal := hsignIdx
      by_cases hsg : i1 < ks.st.cur.n ∧
          (ks.st.cur.bytes i1 = 0x2B ∨ ks.st.cur.bytes i1 = 0x2D)
      · rw [if_pos hsg] at hsignVal
        have hsg_n : i1 < ks.st.cur.n := hsg.1
        have h2 : i2 = i1 + 1 := by simp [hi2, hsignVal]
        have h3 : i1 = i + 1 := hi1
        have hle : i2 ≤ ks.st.cur.n := by omega
        have hlt : i < i2 := by omega
        exact ⟨hle, hlt⟩
      · rw [if_neg hsg] at hsignVal
        have h2 : i2 = i1 := by simp [hi2, hsignVal]
        have h3 : i1 = i + 1 := hi1
        have hle : i2 ≤ ks.st.cur.n := by omega
        have hlt : i < i2 := by omega
        exact ⟨hle, hlt⟩
    have hi_i2 : i < i2 := hi2_props.2
    by_cases hdig : i2 ≥ ks.st.cur.n ∨
        tinyIsDigit (ks.st.cur.bytes i2) = false
    · rw [if_pos hdig]
      exact tinyFallbackResult_post (tinySameFallbackErrPost hkey hherr hitems0)
    · rw [if_neg hdig]
      have hi2_lt : i2 < ks.st.cur.n := by
        by_cases hlt : i2 < ks.st.cur.n
        · exact hlt
        · exact False.elim (hdig (Or.inl (Nat.le_of_not_lt hlt)))
      have hdigit : tinyIsDigit (ks.st.cur.bytes i2) = true := by
        cases hd : tinyIsDigit (ks.st.cur.bytes i2) with
        | false => exact False.elim (hdig (Or.inr hd))
        | true => rfl
      have hbounds := tinyNumberExpLoop_le ks.st.cur.bytes ks.st.cur.n
        (ks.st.cur.n - i2) i2 0 false (Nat.le_of_lt hi2_lt)
      rcases hloop : tinyNumberExpLoop ks.st.cur.bytes ks.st.cur.n
          (ks.st.cur.n - i2) i2 0 false with ⟨j, e, big⟩
      dsimp only
      have hbounds' : i2 ≤ j ∧ j ≤ ks.st.cur.n := by
        simpa [hloop] using hbounds
      have hb_le : i2 ≤ j := hbounds'.1
      have hstartj : ks.st.cur.i < j := by omega
      exact tinyNumberFinish_contract hspec hkey hherr hitems0
        neg j mant nd frac overflow (esign * Int.ofNat e) big true
        hbounds'.2 hstartj
  · rw [if_neg hexp]
    exact tinyNumberFinish_contract hspec hkey hherr hitems0
      neg i mant nd frac overflow 0 false isFloat hi_le hstart

private theorem tinyNumberFracPhase_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ks) (hherr : ks.st.inv.err = none)
    (hitems0 : ks.st.items = [])
    (neg : Bool) (i mant nd : Nat) (overflow : Bool) (frac : Nat)
    (hi_le : i ≤ ks.st.cur.n) (hstart : ks.st.cur.i < i) :
    let out := tinyNumberFracPhase S E ops ks neg i mant nd overflow frac
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  unfold tinyNumberFracPhase
  dsimp only
  by_cases hdot : i < ks.st.cur.n ∧ ks.st.cur.bytes i = 0x2E
  · rw [if_pos hdot]
    generalize hi1_0 : i + 1 = i1
    have hi1 : i1 = i + 1 := hi1_0.symm
    by_cases hbad : i1 ≥ ks.st.cur.n ∨
        tinyIsDigit (ks.st.cur.bytes i1) = false
    · rw [if_pos hbad]
      exact tinyFallbackResult_post (tinySameFallbackErrPost hkey hherr hitems0)
    · rw [if_neg hbad]
      have hi1_lt : i1 < ks.st.cur.n := by
        by_cases hlt : i1 < ks.st.cur.n
        · exact hlt
        · exact False.elim (hbad (Or.inl (Nat.le_of_not_lt hlt)))
      have hdigit : tinyIsDigit (ks.st.cur.bytes i1) = true := by
        cases hd : tinyIsDigit (ks.st.cur.bytes i1) with
        | false => exact False.elim (hbad (Or.inr hd))
        | true => rfl
      have hbounds := tinyNumberDigitLoop_le ks.st.cur.bytes ks.st.cur.n
        (ks.st.cur.n - i1) i1 mant nd overflow (Nat.le_of_lt hi1_lt)
      rcases hloop : tinyNumberDigitLoop ks.st.cur.bytes ks.st.cur.n
          (ks.st.cur.n - i1) i1 mant nd overflow with
        ⟨j, m', nd', ov', cnt⟩
      dsimp only
      have hbounds' : i1 ≤ j ∧ j ≤ ks.st.cur.n := by
        simpa [hloop] using hbounds
      have hb_le : i1 ≤ j := hbounds'.1
      have hstartj : ks.st.cur.i < j := by omega
      exact tinyNumberExpPhase_contract hspec hkey hherr hitems0
        neg j m' nd' (frac + cnt) ov' true hbounds'.2 hstartj
  · rw [if_neg hdot]
    exact tinyNumberExpPhase_contract hspec hkey hherr hitems0
      neg i mant nd frac overflow false hi_le hstart

private theorem tinyNumberIntPhase_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState}
    (hkey : TinyKeyInvariant S m0 ks) (hherr : ks.st.inv.err = none)
    (hitems0 : ks.st.items = [])
    (neg : Bool) (i : Nat)
    (hi_le : i ≤ ks.st.cur.n) (hstart : ks.st.cur.i ≤ i) :
    let out := tinyNumberIntPhase S E ops ks neg i
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
    (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  unfold tinyNumberIntPhase
  dsimp only
  by_cases hge : i ≥ ks.st.cur.n
  · rw [if_pos hge]
    exact tinyFallbackResult_post (tinySameFallbackErrPost hkey hherr hitems0)
  · rw [if_neg hge]
    have hi_lt : i < ks.st.cur.n := Nat.lt_of_not_ge hge
    generalize hc0_0 : ks.st.cur.bytes i = c0
    have hc0 : c0 = ks.st.cur.bytes i := hc0_0.symm
    by_cases h0 : c0 = 0x30
    · rw [if_pos h0]
      have hi1_le : i + 1 ≤ ks.st.cur.n := by omega
      have hstart1 : ks.st.cur.i < i + 1 := by omega
      exact tinyNumberFracPhase_contract hspec hkey hherr hitems0
        neg (i + 1) 0 1 false 0 hi1_le hstart1
    · rw [if_neg h0]
      by_cases hdig : (0x31 : UInt8) ≤ c0 ∧ c0 ≤ (0x39 : UInt8)
      · rw [if_pos hdig]
        have h30 : (0x30 : UInt8) ≤ c0 := by
          rw [UInt8.le_iff_toNat_le]
          have h49 : 49 ≤ c0.toNat := by
            simpa using (UInt8.le_iff_toNat_le.mp hdig.1)
          show 48 ≤ c0.toNat
          omega
        have hdigit : tinyIsDigit (ks.st.cur.bytes i) = true := by
          rw [← hc0]
          exact tinyIsDigit_of_bounds h30 hdig.2
        have hbounds := tinyNumberDigitLoop_le ks.st.cur.bytes ks.st.cur.n
          (ks.st.cur.n - i) i 0 0 false (Nat.le_of_lt hi_lt)
        have hadv := tinyNumberDigitLoop_advance ks.st.cur.bytes ks.st.cur.n
          (ks.st.cur.n - i) i 0 0 false (Nat.sub_pos_of_lt hi_lt) hi_lt hdigit
        rcases hloop : tinyNumberDigitLoop ks.st.cur.bytes ks.st.cur.n
            (ks.st.cur.n - i) i 0 0 false with ⟨j, m, nd, ov, cnt⟩
        dsimp only
        have hbounds' : i ≤ j ∧ j ≤ ks.st.cur.n := by
          simpa [hloop] using hbounds
        have hadv' : i + 1 ≤ j := by
          simpa [hloop] using hadv
        have hstartj : ks.st.cur.i < j := by omega
        exact tinyNumberFracPhase_contract hspec hkey hherr hitems0
          neg j m nd ov 0 hbounds'.2 hstartj
      · rw [if_neg hdig]
        exact tinyFallbackResult_post (tinySameFallbackErrPost hkey hherr hitems0)

/-! ## Source method contracts -/

/-- Complete `Tiny.number` source method contract. -/
theorem tinyNumberStep_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops) (m0 : Mem) :
    TinyFullMethodSpec S m0 (tinyNumberStep S E ops) := by
  unfold TinyFullMethodSpec
  intro ks hkey hitems herr hi hn
  unfold tinyNumberStep
  dsimp only
  by_cases hge : ks.st.cur.i ≥ ks.st.cur.n
  · rw [if_pos hge]
    exact tinyFallbackResult_post (tinySameFallbackErrPost hkey herr hitems)
  · rw [if_neg hge]
    have hi_lt : ks.st.cur.i < ks.st.cur.n := Nat.lt_of_not_ge hge
    generalize hi0_0 :
      (if ks.st.cur.bytes ks.st.cur.i = 0x2D then
        ks.st.cur.i + 1 else ks.st.cur.i) = i0
    have hi0 : i0 =
      (if ks.st.cur.bytes ks.st.cur.i = 0x2D then
        ks.st.cur.i + 1 else ks.st.cur.i) := hi0_0.symm
    by_cases hge0 : i0 ≥ ks.st.cur.n
    · rw [if_pos hge0]
      exact tinyFallbackResult_post (tinySameFallbackErrPost hkey herr hitems)
    · rw [if_neg hge0]
      have hi0_lt : i0 < ks.st.cur.n := Nat.lt_of_not_ge hge0
      have hstart_le : ks.st.cur.i ≤ i0 := by
        by_cases h : ks.st.cur.bytes ks.st.cur.i = 0x2D
        · have h1 : i0 = ks.st.cur.i + 1 := by
            rw [hi0]
            exact if_pos h
          omega
        · have h1 : i0 = ks.st.cur.i := by
            rw [hi0]
            exact if_neg h
          omega
      exact tinyNumberIntPhase_contract hspec hkey herr hitems
        (decide (ks.st.cur.bytes ks.st.cur.i = 0x2D)) i0
        (Nat.le_of_lt hi0_lt) hstart_le

/-- Complete key-paired `Tiny.literal` source method contract. -/
theorem tinyLiteralStepKey_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops) (m0 : Mem) :
    TinyFullMethodSpec S m0 (tinyLiteralStepKey S E ops) := by
  unfold TinyFullMethodSpec
  intro ks hkey hitems herr hi hn
  unfold tinyLiteralStepKey
  dsimp only
  generalize hstart : ks.st.cur.i = start
  have hstart' : start = ks.st.cur.i := hstart.symm
  generalize hc0 : ks.st.cur.bytes start = c0
  have hc0' : c0 = ks.st.cur.bytes start := hc0.symm
  generalize htext0 : tinyLiteralTextFor c0 = text
  have htext : text = tinyLiteralTextFor c0 := htext0.symm
  generalize hafter : start + text.length = after
  have htextPos : 0 < text.length := by
    rw [htext]
    exact tinyLiteralTextFor_nonempty c0
  have hstart_lt : ks.st.cur.i < after := by omega
  by_cases hge : start ≥ ks.st.cur.n
  · rw [if_pos hge]
    exact tinyFallbackResult_post (tinySameFallbackErrPost hkey herr hitems)
  · rw [if_neg hge]
    by_cases hgt : after > ks.st.cur.n
    · rw [if_pos hgt]
      exact tinyFallbackResult_post (tinySameFallbackErrPost hkey herr hitems)
    · rw [if_neg hgt]
      have hafter_le : after ≤ ks.st.cur.n := Nat.le_of_not_gt hgt
      by_cases hmatch : tinyMatchBytesFrom ks.st.cur.bytes start text = false
      · rw [if_pos hmatch]
        exact tinyFallbackResult_post (tinySameFallbackErrPost hkey herr hitems)
      · rw [if_neg hmatch]
        have hmatchTrue : tinyMatchBytesFrom ks.st.cur.bytes start text = true := by
          cases h : tinyMatchBytesFrom ks.st.cur.bytes start text with
          | false => exact False.elim (hmatch h)
          | true => rfl
        by_cases hrun : after < ks.st.cur.n ∧
            tinyIsRunEnd (ks.st.cur.bytes after) = false
        · rw [if_pos hrun]
          exact tinyFallbackResult_post (tinySameFallbackErrPost hkey herr hitems)
        · rw [if_neg hrun]
          generalize hksPos0 :
            ({ ks with st := { ks.st with cur := { ks.st.cur with i := after } } }) =
              ksPos
          have hksPos : ksPos =
              { ks with st := { ks.st with cur := { ks.st.cur with i := after } } } :=
            hksPos0.symm
          have hkeyPos : TinyKeyInvariant S m0 ksPos := by
            simpa [hksPos] using tinyKeyCursorInvariant hkey hafter_le
          have herrPos : ksPos.st.inv.err = none := by
            simpa [hksPos] using herr
          by_cases hc0T : c0 = 0x74
          · rw [if_pos hc0T]
            let ks' : TinyKeyClientState :=
              { ksPos with st := { ksPos.st with
                inv := ksPos.st.inv.retainCachedModel S.true } }
            have hokEq : ops.newTrue ksPos = (.ok S.true, ks') :=
              (hspec.newTrue_eq hkeyPos).1
            have hframe : TinyKeyFrame S m0 ksPos ks' :=
              (hspec.newTrue_eq hkeyPos).2
            have hlive : ksPos.st.inv.heap.live S.true = true :=
              multiSafe_true_live hkeyPos.tiny.multiSafe
            have hpost : TinyMethodOkPost S m0 ks S.true ks' :=
              tinyRetainedOkPost hkey hksPos hstart_lt hafter_le hitems
                herrPos hframe rfl hlive
            simp only [hokEq, tinyKeyLiftFail]
            refine ⟨?_, ?_⟩
            · intro o ho
              injection ho with h
              rw [← h]
              exact hpost
            · intro e he
              cases he
          · rw [if_neg hc0T]
            by_cases hc0F : c0 = 0x66
            · rw [if_pos hc0F]
              let ks' : TinyKeyClientState :=
                { ksPos with st := { ksPos.st with
                  inv := ksPos.st.inv.retainCachedModel S.false } }
              have hokEq : ops.newFalse ksPos = (.ok S.false, ks') :=
                (hspec.newFalse_eq hkeyPos).1
              have hframe : TinyKeyFrame S m0 ksPos ks' :=
                (hspec.newFalse_eq hkeyPos).2
              have hlive : ksPos.st.inv.heap.live S.false = true :=
                multiSafe_false_live hkeyPos.tiny.multiSafe
              have hpost : TinyMethodOkPost S m0 ks S.false ks' :=
                tinyRetainedOkPost hkey hksPos hstart_lt hafter_le hitems
                  herrPos hframe rfl hlive
              simp only [hokEq, tinyKeyLiftFail]
              refine ⟨?_, ?_⟩
              · intro o ho
                injection ho with h
                rw [← h]
                exact hpost
              · intro e he
                cases he
            · rw [if_neg hc0F]
              let ks' : TinyKeyClientState :=
                { ksPos with st := { ksPos.st with
                  inv := ksPos.st.inv.retainCachedModel S.none } }
              have hokEq : ops.newNone ksPos = (.ok S.none, ks') :=
                (hspec.newNone_eq hkeyPos).1
              have hframe : TinyKeyFrame S m0 ksPos ks' :=
                (hspec.newNone_eq hkeyPos).2
              have hlive : ksPos.st.inv.heap.live S.none = true :=
                multiSafe_none_live hkeyPos.tiny.multiSafe
              have hpost : TinyMethodOkPost S m0 ks S.none ks' :=
                tinyRetainedOkPost hkey hksPos hstart_lt hafter_le hitems
                  herrPos hframe rfl hlive
              simp only [hokEq, tinyKeyLiftFail]
              refine ⟨?_, ?_⟩
              · intro o ho
                injection ho with h
                rw [← h]
                exact hpost
              · intro e he
                cases he

#print axioms tinyNumberStep_contract
#print axioms tinyLiteralStepKey_contract

end Zjson.MemoryBridge
