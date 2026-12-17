/-
# The native entry contracts

The public entry's two contracts — the status word is zero exactly when the
reference accepts, and a reference success carries the packed tape's exact
16 + 8 * count extent with its ordered records decoding to the reference's
tokens — derived from the staging run, the body split and the reference
agreement rather than assumed.

The producer is `nativeTapeRun`, an `@[extern]` constant with no Lean equation,
so every fact about its returned object is a field of `NativeEntryBridge`: a
per-input structure carrying the staging outcome existentially, the walk-entry
premises projected onto the staging/body bundle, the two status directions, the
early refusal branches, the absence of an allocation outcome, the bad-UTF-8
replay, the zero-status record layout at the walk's count and tape, and the
scanning arm's reference-to-model direction. Each per-outcome field is guarded by
`StageRun` at that input, so the structure describes the execution the compiled
branch actually took rather than every model branch the staging relation
permits. Every field is a row in the pin's external-assumption register.

The record layout is not an assumption at the token level: the packed word's
bitfield extraction and the record inverse (`recordToken_packedToken`) make
`NativeTapeOutput.decode` a derivation from the layout and the reference's span
bound, not a bridge field.

The trace fixtures are the ordinary success at `true` and the raw-noncharacter
refusal, the latter traced through the policy body to the exposed public reason
and offset and replayed through the native object.
-/
import Zjson.ReleaseFast.Public.Output
import Zjson.ReleaseFast.Public.Walk
import Zjson.ReleaseFast.Public.Staging
import Zjson.ReleaseFast.Staging.Branch
import Zjson.ReleaseFast.Body.Fixtures
import Zjson.ReleaseFast.Body.Split
import Zjson.ReleaseFast.Boundary.Split
import Zjson.ReleaseFast.Boundary.RefusalWitnesses
import Zjson.ReleaseFast.Safety.Access
import Zjson.ReleaseFast.Policy.Adapter
import Zjson.ParserProof.Core.Inventory
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.ReferenceFull.Agreement
import Zjson.ParserProof.Agreement.Defs
import Zjson.JsonSurface.Writer.Contract
import LeanLLVM.JSON.ParseNative
import LeanLLVM.JSON.Parse
import LeanLLVM.JSON.ByteString
import LeanLLVM.JSON.Correct

set_option autoImplicit false

namespace Zjson.ReleaseFast.Public

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBytes
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ReferenceFull
open Zjson.ParserProof.Provenance
open Zjson.Semantics.Model
open Zjson.ReleaseFast.Staging
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Body
open Zjson.ReleaseFast.Policy
open Zjson.ReleaseFast.Boundary
open Zjson.ReleaseFast.Safety
open Zjson.JsonSurface.Writer

/-! ## Adapter input, model decision and document bridges -/

/-- The adapter input a caller's byte string denotes at the default limits. -/
def adapterOf (bs : ByteArray) : AdapterInput :=
  { data := bs.toList.map UInt8.toNat
    maxInput := Limits.default.maxInput
    maxDepth := Limits.default.maxDepth
    maxTokens := Limits.default.maxTokens }

/-- The compiled decision at a staged state: the dispatched walk accepted and no
read entry's policy body step refuses. -/
def ModelAccepts (st : Staged) : Prop :=
  (stagedWalk st).res = .ok ∧
    ∀ k, k < st.ep.length →
      (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st k)).inside = false →
      st.doc.getD (StagedBodyQuote st k) 0 = 0x22 →
      ¬ StagedBodyStepRefuses st k

/-- The adapter input's logical bytes are the caller's bytes verbatim. -/
theorem bytesOf_adapterOf (bs : ByteArray) : bytesOf ((adapterOf bs).data) = bs := by
  unfold bytesOf adapterOf
  have hmap : ∀ l : List UInt8, (l.map UInt8.toNat).map UInt8.ofNat = l := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  rw [hmap bs.toList, ByteString.literal_toList]

/-- The staged document is the adapter input's logical bytes. -/
theorem docBytes_staged_eq {a : AdapterInput} {st : Staged}
    (h : StageRun a (.staged st)) : docBytes (stagedState st) st.n = bytesOf a.data := by
  unfold docBytes
  have hs := staged_fields h
  show bytesOf (st.doc.take st.n) = bytesOf a.data
  rw [hs.docEq, hs.nEq]
  simp [AdapterInput.n]

/-- An in-limit caller byte string satisfies the adapter's public precondition. -/
theorem adapterPre_adapterOf {bs : ByteArray}
    (h : bs.size ≤ Limits.default.maxInput) : AdapterPre (adapterOf bs) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · intro j hj
    simp only [adapterOf] at hj ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hb : bs.toList[j]? with
    | none => simp
    | some b => simpa using UInt8.toNat_lt_size b
  · simpa [adapterOf, AdapterInput.n, ByteString.toList_length] using h

example : bytesOf ((adapterOf adapterTrueBytes).data) = adapterTrueBytes :=
  bytesOf_adapterOf _

example : AdapterPre (adapterOf "true".toUTF8) :=
  adapterPre_adapterOf (by decide)

/-! ## The walk-entry premises projected onto the staging bundle -/

/-- The walk-entry premises the entry contracts read, projected onto the
staging/body bundle: the adapter precondition, the staged branch, the narrowed
body premise and the named prefilter soundness. The heap link and the count
equality are dropped because only the heap-level `memSafe` reads them. -/
structure StagedEntryPremises (a : AdapterInput) (st : Staged) : Prop where
  pre : AdapterPre a
  run : StageRun a (.staged st)
  clean : StagedBodyClean st
  pref : StagedPrefilterSound st

/-- Every walk-entry premise set projects onto the staging bundle. -/
theorem WalkEntryPremises.toStagedEntryPremises {a : AdapterInput} {st : Staged}
    {h : Heap} {c : Ctor} (hp : WalkEntryPremises a st h c) : StagedEntryPremises a st :=
  { pre := hp.pre, run := hp.run, clean := hp.clean, pref := hp.pref }

/-- The staging bundle reconstructs the walk-entry premises once the heap link
and the count equality are supplied. -/
theorem StagedEntryPremises.toWalkEntryPremises {a : AdapterInput} {st : Staged}
    (hp : StagedEntryPremises a st) {h : Heap} {c : Ctor}
    (link : InitLink h c (stagedState st)) (nEq : st.n = c.n) :
    WalkEntryPremises a st h c :=
  { pre := hp.pre, run := hp.run, clean := hp.clean, pref := hp.pref,
    link := link, nEq := nEq }

/-- The staging bundle and the walk-entry premises agree up to the heap link. -/
theorem stagedEntryPremises_iff {a : AdapterInput} {st : Staged} {h : Heap} {c : Ctor}
    (link : InitLink h c (stagedState st)) (nEq : st.n = c.n) :
    StagedEntryPremises a st ↔ WalkEntryPremises a st h c :=
  ⟨fun hp => hp.toWalkEntryPremises link nEq, fun hp => hp.toStagedEntryPremises⟩

/-! ## The bundle at the ordinary-success fixture -/

private theorem stTrue_getD_ne_quote (k : Nat) :
    stTrue.doc.getD (ModelFull.epAt (stagedBase stTrue) k) 0 ≠ 0x22 := by
  have hle : ModelFull.epAt (stagedBase stTrue) k ≤ 4 :=
    Safety.staged_epAt_le (st := stTrue) stTrue_run k
  have hcases : ModelFull.epAt (stagedBase stTrue) k = 0 ∨
      ModelFull.epAt (stagedBase stTrue) k = 1 ∨
      ModelFull.epAt (stagedBase stTrue) k = 2 ∨
      ModelFull.epAt (stagedBase stTrue) k = 3 ∨
      ModelFull.epAt (stagedBase stTrue) k = 4 := by omega
  rcases hcases with h | h | h | h | h <;>
    (rw [h]; first | decide | with_unfolding_all decide)

private theorem stTrue_bodyClean : StagedBodyClean stTrue where
  span := ⟨fun k _ _ hquote => absurd hquote (stTrue_getD_ne_quote k)⟩
  utf8 := fun k _ _ hquote => absurd hquote (stTrue_getD_ne_quote k)

private theorem stTrue_pref : StagedPrefilterSound stTrue := by
  intro _ k _ _ hquote
  exact absurd hquote (stTrue_getD_ne_quote k)

/-- The staging bundle is inhabited at the ordinary-success fixture. -/
theorem stEntryPremises_true : StagedEntryPremises aTrue stTrue :=
  { pre := aTrue_pre, run := stTrue_run, clean := stTrue_bodyClean, pref := stTrue_pref }

/-- The real walk-entry record at the ordinary-success fixture, through the
initialisation link and the walk entry. -/
theorem walkEntryOutcome_true : WalkEntryOutcome aTrue stTrue r4Heap r4Ctor :=
  walkEntry (stEntryPremises_true.toWalkEntryPremises r4InitLink rfl)

/-! ## The named bridge and its assumption register -/

/-- The nine facts the compiled producer contributes to the entry contracts.
Each is a row in the pin's external-assumption register; no free outcome
selector and no object fact outside a `StageRun`-guarded field. -/
inductive BridgeField where
  | overLimit
  | run
  | premises
  | statusModel
  | statusEarly
  | noAlloc
  | utf8RefusalReplay
  | layout
  | polRefines
deriving Repr, DecidableEq

/-- The fact each bridge field states. -/
def BridgeField.statement : BridgeField → String
  | .overLimit =>
      "a caller input above the default input limit has a nonzero status word"
  | .run =>
      "at every in-limit input the compiled staging branch returns one StageRun outcome"
  | .premises =>
      "at every staged outcome the walk-entry premises hold"
  | .statusModel =>
      "the status word is zero exactly when the compiled model accepts the staged state"
  | .statusEarly =>
      "the byte-order-mark and bad-UTF-8 branches have a nonzero status word"
  | .noAlloc =>
      "the compiled branch returns no allocation failure outcome"
  | .utf8RefusalReplay =>
      "the bad-UTF-8 branch's reference parse is refused with an invalid error"
  | .layout =>
      "on zero status the object is the 16-byte header plus one eight-byte record per walk tape word"
  | .polRefines =>
      "on the scanning arm a reference success is a model acceptance"

/-- The pin assumption that carries each bridge field. -/
def BridgeField.assumption : BridgeField → ExternalAssumption
  | .overLimit => .abiObjectLayout
  | .run => .abiObjectLayout
  | .premises => .externContracts
  | .statusModel => .nativeDecisionAgreement
  | .statusEarly => .abiObjectLayout
  | .noAlloc => .abiObjectLayout
  | .utf8RefusalReplay => .adapterRefusalReplay
  | .layout => .abiObjectLayout
  | .polRefines => .nativeDecisionAgreement

/-- Every bridge field, in register order. -/
def bridgeFields : List BridgeField :=
  [.overLimit, .run, .premises, .statusModel, .statusEarly,
   .noAlloc, .utf8RefusalReplay, .layout, .polRefines]

theorem bridgeFields_complete (f : BridgeField) : f ∈ bridgeFields := by
  cases f <;> decide

set_option maxRecDepth 1000000 in
theorem bridgeFields_named :
    bridgeFields.all (fun f => decide (f.statement ≠ "")) = true := by
  decide

set_option maxRecDepth 1000000 in
theorem bridgeFields_pinned :
    bridgeFields.all (fun f => decide (f.assumption ∈ externalAssumptions)) = true := by
  decide

example : bridgeFields.length = 9 := by decide

/-- The producer-side facts the entry contracts rest on, at every input. Each
per-outcome field is guarded by the staging branch the compiled producer took and,
where it concerns the record layout, by the zero status word. -/
structure NativeEntryBridge : Prop where
  overLimit : ∀ bs, Limits.default.maxInput < bs.size →
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0
  run : ∀ bs, bs.size ≤ Limits.default.maxInput →
    ∃ o : StageOutcome, StageRun (adapterOf bs) o
  premises : ∀ bs st, StageRun (adapterOf bs) (.staged st) →
    StagedEntryPremises (adapterOf bs) st
  statusModel : ∀ bs st, StageRun (adapterOf bs) (.staged st) →
    ((readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 ↔ ModelAccepts st)
  statusEarly : ∀ bs o, StageRun (adapterOf bs) o →
    (o = .byteOrderMark ∨ ∃ off, o = .badUtf8 off) →
      (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0
  noAlloc : ∀ bs o, StageRun (adapterOf bs) o →
    o ≠ .adapterNoMemory ∧ o ≠ .allocFail
  utf8RefusalReplay : ∀ bs off, StageRun (adapterOf bs) (.badUtf8 off) →
    ∃ e : Reject, parseBytes Limits.default bs = .error (.invalid e)
  layout : ∀ bs st, StageRun (adapterOf bs) (.staged st) →
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 →
      (nativeObject bs).size = 16 + 8 * (stagedWalk st).state.count ∧
        (List.range (stagedWalk st).state.count).map
          (fun i => (readWord (nativeObject bs) (recordOffset i)).toNat) =
            (stagedWalk st).state.tape
  polRefines : ∀ bs st, StageRun (adapterOf bs) (.staged st) →
    st.anyHi = true →
      (∃ rt : Tape, parseBytes Limits.default bs = .ok rt) → ModelAccepts st

/-! ## The packed record's bitfield extraction and its inverse -/

set_option linter.unusedVariables false in
theorem packedWord_add (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    packedWord tag start stop = tag + start * 2 ^ 4 + stop * 2 ^ 34 := by
  have hXlt : start <<< 4 < 2 ^ 34 := by
    rw [Nat.shiftLeft_eq]
    calc start * 2 ^ 4 < 2 ^ 30 * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hs (by decide)
      _ = 2 ^ 34 := by rw [← Nat.pow_add]
  have hXtag : (start <<< 4) + tag < 2 ^ 34 := by
    rw [Nat.shiftLeft_eq]
    have hle : start * 2 ^ 4 ≤ 2 ^ 34 - 16 := by
      have hs' : start ≤ 2 ^ 30 - 1 := by omega
      calc start * 2 ^ 4 ≤ (2 ^ 30 - 1) * 2 ^ 4 := Nat.mul_le_mul_right _ hs'
        _ = 2 ^ 34 - 16 := by decide
    omega
  have step1 : tag ||| (start <<< 4) = (start <<< 4) + tag := by
    rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm start (2 ^ 4)]
    exact (Nat.two_pow_add_eq_or_of_lt ht start).symm
  have step2 : ((start <<< 4) + tag) ||| (stop <<< 34) = (stop <<< 34) + ((start <<< 4) + tag) := by
    rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm stop (2 ^ 34)]
    exact (Nat.two_pow_add_eq_or_of_lt hXtag stop).symm
  calc packedWord tag start stop
      = (tag ||| (start <<< 4)) ||| (stop <<< 34) := rfl
    _ = ((start <<< 4) + tag) ||| (stop <<< 34) := by rw [step1]
    _ = (stop <<< 34) + ((start <<< 4) + tag) := step2
    _ = tag + start * 2 ^ 4 + stop * 2 ^ 34 := by
        rw [Nat.shiftLeft_eq]; omega

example : packedWord 7 0 4 = 7 + 0 * 2 ^ 4 + 4 * 2 ^ 34 :=
  packedWord_add 7 0 4 (by decide) (by decide) (by decide)

theorem packedWord_and (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    packedWord tag start stop &&& (2 ^ 4 - 1) = tag := by
  rw [packedWord_add tag start stop ht hs hp, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem packedWord_div4 (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    packedWord tag start stop >>> 4 &&& (2 ^ 30 - 1) = start := by
  rw [Nat.shiftRight_eq_div_pow, packedWord_add tag start stop ht hs hp,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem packedWord_div34 (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    packedWord tag start stop >>> 34 &&& (2 ^ 30 - 1) = stop := by
  rw [Nat.shiftRight_eq_div_pow, packedWord_add tag start stop ht hs hp,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem packedWord_lt_two_pow_64 (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    packedWord tag start stop < 2 ^ 64 := by
  have hXlt : start <<< 4 < 2 ^ 34 := by
    rw [Nat.shiftLeft_eq]
    calc start * 2 ^ 4 < 2 ^ 30 * 2 ^ 4 := Nat.mul_lt_mul_of_pos_right hs (by decide)
      _ = 2 ^ 34 := by rw [← Nat.pow_add]
  have hYlt : stop <<< 34 < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    calc stop * 2 ^ 34 < 2 ^ 30 * 2 ^ 34 := Nat.mul_lt_mul_of_pos_right hp (by decide)
      _ = 2 ^ 64 := by rw [← Nat.pow_add]
  have htag34 : tag < 2 ^ 34 := by omega
  have hmid : tag ||| (start <<< 4) < 2 ^ 34 := Nat.or_lt_two_pow htag34 hXlt
  have hmid64 : tag ||| (start <<< 4) < 2 ^ 64 := by omega
  exact Nat.or_lt_two_pow hmid64 hYlt

theorem recKind_ofNat (w : Nat) (hw : w < 2 ^ 64) :
    recKind (UInt64.ofNat w) = w % 16 := by
  unfold recKind
  rw [UInt64.toNat_and]
  have hw' : (UInt64.ofNat w).toNat = w := by
    rw [show UInt64.ofNat w = (OfNat.ofNat w : UInt64) from rfl, UInt64.toNat_ofNat,
      Nat.mod_eq_of_lt hw]
  rw [hw']
  have hm : (0xF : UInt64).toNat = 15 := by decide
  rw [hm]
  rw [show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem recStart_ofNat (w : Nat) (hw : w < 2 ^ 64) :
    recStart (UInt64.ofNat w) = (w >>> 4) % 2 ^ 30 := by
  unfold recStart
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hw' : (UInt64.ofNat w).toNat = w := by
    rw [show UInt64.ofNat w = (OfNat.ofNat w : UInt64) from rfl, UInt64.toNat_ofNat,
      Nat.mod_eq_of_lt hw]
  rw [hw']
  have h4 : (4 : UInt64).toNat % 64 = 4 := by decide
  rw [h4]
  have hm : (0x3FFFFFFF : UInt64).toNat = 2 ^ 30 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

theorem recStop_ofNat (w : Nat) (hw : w < 2 ^ 64) :
    recStop (UInt64.ofNat w) = (w >>> 34) % 2 ^ 30 := by
  unfold recStop
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight]
  have hw' : (UInt64.ofNat w).toNat = w := by
    rw [show UInt64.ofNat w = (OfNat.ofNat w : UInt64) from rfl, UInt64.toNat_ofNat,
      Nat.mod_eq_of_lt hw]
  rw [hw']
  have h34 : (34 : UInt64).toNat % 64 = 34 := by decide
  rw [h34]
  have hm : (0x3FFFFFFF : UInt64).toNat = 2 ^ 30 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

theorem recKind_packedWord (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    recKind (UInt64.ofNat (packedWord tag start stop)) = tag := by
  rw [recKind_ofNat _ (packedWord_lt_two_pow_64 tag start stop ht hs hp)]
  rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.and_two_pow_sub_one_eq_mod]
  exact packedWord_and tag start stop ht hs hp

example : recKind (UInt64.ofNat (packedWord 7 0 4)) = 7 :=
  recKind_packedWord 7 0 4 (by decide) (by decide) (by decide)

theorem recStart_packedWord (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    recStart (UInt64.ofNat (packedWord tag start stop)) = start := by
  rw [recStart_ofNat _ (packedWord_lt_two_pow_64 tag start stop ht hs hp)]
  rw [← Nat.and_two_pow_sub_one_eq_mod]
  exact packedWord_div4 tag start stop ht hs hp

theorem recStop_packedWord (tag start stop : Nat)
    (ht : tag < 2 ^ 4) (hs : start < 2 ^ 30) (hp : stop < 2 ^ 30) :
    recStop (UInt64.ofNat (packedWord tag start stop)) = stop := by
  rw [recStop_ofNat _ (packedWord_lt_two_pow_64 tag start stop ht hs hp)]
  rw [← Nat.and_two_pow_sub_one_eq_mod]
  exact packedWord_div34 tag start stop ht hs hp

theorem recordToken_packedToken (t : Token)
    (hs : t.span.start < 2 ^ 30) (hp : t.span.stop < 2 ^ 30) :
    recordToken (UInt64.ofNat (packedToken t)) = t := by
  cases t with
  | punct k s =>
      cases k with
      | openBracket =>
          simp only [packedToken, TAG_OPEN_ARRAY]
          have hk := recKind_packedWord 0 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 0 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 0 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
      | closeBracket =>
          simp only [packedToken, TAG_CLOSE_ARRAY]
          have hk := recKind_packedWord 1 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 1 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 1 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
      | openBrace =>
          simp only [packedToken, TAG_OPEN_OBJECT]
          have hk := recKind_packedWord 2 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 2 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 2 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
      | closeBrace =>
          simp only [packedToken, TAG_CLOSE_OBJECT]
          have hk := recKind_packedWord 3 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 3 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 3 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
      | comma =>
          simp only [packedToken, TAG_COMMA]
          have hk := recKind_packedWord 4 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 4 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 4 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
      | colon =>
          simp only [packedToken, TAG_COLON]
          have hk := recKind_packedWord 5 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 5 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 5 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
  | null s =>
      simp only [packedToken, TAG_NULL]
      have hk := recKind_packedWord 6 s.start s.stop (by decide) hs hp
      have hqs := recStart_packedWord 6 s.start s.stop (by decide) hs hp
      have hqe := recStop_packedWord 6 s.start s.stop (by decide) hs hp
      simp [recordToken, hk, hqs, hqe]
  | bool b s =>
      cases b with
      | true =>
          simp only [packedToken, TAG_TRUE]
          have hk := recKind_packedWord 7 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 7 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 7 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
      | false =>
          simp only [packedToken, TAG_FALSE]
          have hk := recKind_packedWord 8 s.start s.stop (by decide) hs hp
          have hqs := recStart_packedWord 8 s.start s.stop (by decide) hs hp
          have hqe := recStop_packedWord 8 s.start s.stop (by decide) hs hp
          simp [recordToken, hk, hqs, hqe]
  | number s =>
      simp only [packedToken, TAG_NUMBER]
      have hk := recKind_packedWord 9 s.start s.stop (by decide) hs hp
      have hqs := recStart_packedWord 9 s.start s.stop (by decide) hs hp
      have hqe := recStop_packedWord 9 s.start s.stop (by decide) hs hp
      simp [recordToken, hk, hqs, hqe]
  | string s =>
      simp only [packedToken, TAG_STRING]
      have hk := recKind_packedWord 10 s.start s.stop (by decide) hs hp
      have hqs := recStart_packedWord 10 s.start s.stop (by decide) hs hp
      have hqe := recStop_packedWord 10 s.start s.stop (by decide) hs hp
      simp [recordToken, hk, hqs, hqe]

example : recordToken (UInt64.ofNat (packedToken (.bool true ⟨0, 4⟩))) =
    .bool true ⟨0, 4⟩ :=
  recordToken_packedToken _ (by decide) (by decide)

theorem recordToken_packedTokens (l : List Token)
    (hb : ∀ t ∈ l, t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30) :
    (packedTokens l).map (fun w => recordToken (UInt64.ofNat w)) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [packedTokens, List.map_cons]
      rw [recordToken_packedToken a (hb a (by simp)).1 (hb a (by simp)).2]
      rw [show List.map (fun w => recordToken (UInt64.ofNat w)) (List.map packedToken t) = t by
        simpa [packedTokens] using ih (fun x hx => hb x (by simp [hx]))]

theorem checkSpans_bounds {bs : Bytes} :
    ∀ (toks : List Token) (prev : Nat), checkSpans bs toks prev = true →
      ∀ t ∈ toks, t.span.start < t.span.stop ∧ t.span.stop ≤ bs.length := by
  intro toks
  induction toks with
  | nil => intro prev _ t ht; simp at ht
  | cons a rest ih =>
      intro prev h t ht
      unfold checkSpans at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨h.1.1.1.2, h.1.1.2⟩
      · exact ih a.span.stop h.2 t ht

theorem tape_spans_bounded {bs : Bytes} {t : Tape}
    (h : parseBytes Limits.default bs = .ok t) :
    ∀ tok ∈ t.tokens, tok.span.start < 2 ^ 30 ∧ tok.span.stop < 2 ^ 30 := by
  obtain ⟨v, hdec, hin, -⟩ := decodeTape_correct Limits.default bs t h
  have hwf : spansWellFormed t = true := (tape_valid t v hdec).1
  have hb := checkSpans_bounds t.tokens 0 hwf
  have hsize : bs.length ≤ Limits.default.maxInput := by
    by_cases hc : bs.length ≤ Limits.default.maxInput
    · exact hc
    · exfalso
      have hlt : Limits.default.maxInput < bs.length := by omega
      rw [parseRef_inputTooLong Limits.default bs hlt] at h
      cases h
  have hlt : bs.length < 2 ^ 30 := by
    have : Limits.default.maxInput = 1048576 := by decide
    omega
  intro tok htok
  obtain ⟨h1, h2⟩ := hb tok htok
  have h2' : tok.span.stop ≤ bs.length := by rwa [hin] at h2
  exact ⟨by omega, Nat.lt_of_le_of_lt h2' hlt⟩

private theorem decode_of_layout {out : ByteArray} {rt : Tape}
    {walkCount : Nat} {walkTape : List Nat}
    (hpack : (List.range walkCount).map
      (fun i => (readWord out (recordOffset i)).toNat) = walkTape)
    (hcount : walkCount = rt.tokens.length)
    (htape : walkTape = packedTokens rt.tokens)
    (hb : ∀ t ∈ rt.tokens, t.span.start < 2 ^ 30 ∧ t.span.stop < 2 ^ 30) :
    (List.range rt.tokens.length).map
      (fun i => recordToken (readWord out (recordOffset i))) = rt.tokens := by
  have h1 : (List.range rt.tokens.length).map
        (fun i => recordToken (readWord out (recordOffset i))) =
      (List.range rt.tokens.length).map
        (fun i => recordToken (UInt64.ofNat ((readWord out (recordOffset i)).toNat))) := by
    apply List.map_congr_left
    intro i hi
    rw [UInt64.ofNat_toNat]
  rw [h1]
  have h2 : (List.range rt.tokens.length).map
        (fun i => (readWord out (recordOffset i)).toNat) = packedTokens rt.tokens := by
    rw [show rt.tokens.length = walkCount from hcount.symm]
    exact hpack.trans htape
  have h3 : List.map (fun i => recordToken (UInt64.ofNat ((readWord out (recordOffset i)).toNat)))
        (List.range rt.tokens.length)
      = List.map (fun w => recordToken (UInt64.ofNat w))
        (List.map (fun i => (readWord out (recordOffset i)).toNat)
          (List.range rt.tokens.length)) := by
    rw [List.map_map]
    rfl
  rw [h3, h2]
  exact recordToken_packedTokens rt.tokens hb

/-! ## Model acceptance implies reference acceptance -/

/-- Model acceptance at a staged input implies a successful reference parse of
the same document. -/
theorem modelAccepts_refOk {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hclean : StagedBodyClean st) (hpref : StagedPrefilterSound st)
    (hacc : ModelAccepts st) :
    ∃ rt : Tape, parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt := by
  obtain ⟨hok, hnoref⟩ := hacc
  have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩ (stagedState st) := by
    by_cases hany : st.anyHi = true
    · intro k hk hcarry hquote
      rcases stagedBody_step_split hclean hk hcarry hquote with hag | href
      · exact hag.2
      · exact absurd href (hnoref k hk hcarry hquote)
    · have hfalse : st.anyHi = false := by
        cases h : st.anyHi with
        | false => rfl
        | true => exact absurd h hany
      exact bodyOracle_of_stagedBodySafe
        (stagedBodySafe_of_stagedBodyClean hclean
          (stagedBodyNoNoncharacter_of_skip hpref hfalse))
  have hsc := staged_scoredPre (a := a) (st := st)
    (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
  have hwalk : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
      (stagedState st)).res = .ok := by
    simpa [stagedWalk] using hok
  have hres := (scored_accepts_iff hsc hbody).mp hwalk
  simpa [stagedEntryInput, stagedBase] using hres

/-- On the skipping arm model and reference acceptance are equivalent. -/
theorem modelAccepts_iff_refOk_skip {a : AdapterInput} {st : Staged}
    (hpre : AdapterPre a) (hrun : StageRun a (.staged st))
    (hclean : StagedBodyClean st) (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = false) :
    ModelAccepts st ↔
      ∃ rt : Tape, parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt := by
  constructor
  · intro hacc
    exact modelAccepts_refOk hpre hrun hclean hpref hacc
  · intro href
    have hno := stagedBodyNoNoncharacter_of_skip hpref hany
    have hsafe : StagedBodySafe st := stagedBodySafe_of_stagedBodyClean hclean hno
    have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩ (stagedState st) :=
      bodyOracle_of_stagedBodySafe hsafe
    have hsc := staged_scoredPre (a := a) (st := st)
      (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
    refine ⟨?_, ?_⟩
    · have href' : ∃ rt : Tape, parseBytes Limits.default
          (docBytes (stagedState st)
            (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st).base.n) = .ok rt := by
        simpa [stagedEntryInput, stagedBase] using href
      have hwalk := (scored_accepts_iff hsc hbody).mpr href'
      simpa [stagedWalk] using hwalk
    · intro k hk hcarry hquote hrefuse
      have hfalse : (policyScan st.doc (StagedBodyQuote st k)
          (StagedBodyClose st k)).nonchar = false := by
        simpa [policyScan, StagedBodyQuote, StagedBodyClose] using hno k hk hcarry hquote
      have htrue : (policyScan st.doc (StagedBodyQuote st k)
          (StagedBodyClose st k)).nonchar = true := by
        unfold StagedBodyStepRefuses at hrefuse
        obtain ⟨-, ncharAt, sur, surIdx, hscan, -, -, -, -⟩ := hrefuse
        rw [hscan]
      rw [hfalse] at htrue
      cases htrue

example : ModelAccepts stTrue ↔
    ∃ rt, parseBytes Limits.default adapterTrueBytes = .ok rt := by
  simpa [adapterTrueBytes] using
    modelAccepts_iff_refOk_skip aTrue_pre stTrue_run
      stEntryPremises_true.clean stEntryPremises_true.pref rfl

/-! ## The entry contracts from the bridge -/

/-- The status word is zero exactly when the reference accepts, for every input,
under the bridge. -/
theorem nativeStatusAgrees_of_bridge (B : NativeEntryBridge) (bs : ByteArray) :
    NativeStatusAgrees bs := by
  unfold NativeStatusAgrees StatusAgreesAt
  by_cases hlt : Limits.default.maxInput < bs.size
  · have hne := B.overLimit bs hlt
    have he : parseBytes Limits.default bs = .error .inputTooLong := by
      exact parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    constructor
    · intro h0
      exact absurd h0 hne
    · rintro ⟨rt, hok⟩
      rw [he] at hok
      cases hok
  · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
    have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
    obtain ⟨o, hrun⟩ := B.run bs hfit
    cases o with
    | adapterInputTooLong off =>
        exact absurd hrun (adapter_too_long_excluded (a := adapterOf bs) hpre)
    | adapterCapGuard =>
        exact absurd hrun (adapter_cap_guard_uninhabited (a := adapterOf bs))
    | adapterNoMemory =>
        exact absurd rfl (B.noAlloc bs .adapterNoMemory hrun).1
    | capacityFallback =>
        exact absurd hrun (staging_fallback_excluded (a := adapterOf bs) hpre)
    | stagingInputTooLong off =>
        exact absurd hrun (staging_input_too_long_uninhabited (a := adapterOf bs))
    | byteOrderMark =>
        have hne := B.statusEarly bs .byteOrderMark hrun (Or.inl rfl)
        have hpar : parseBytes Limits.default bs =
            .error (.invalid .byteOrderMark) := by
          have h := byteOrderMark_refuses (a := adapterOf bs) hpre hrun
          rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
            simp [AdapterInput.n], bytesOf_adapterOf] at h
          exact h
        constructor
        · intro h0
          exact absurd h0 hne
        · rintro ⟨rt, hok⟩
          rw [hpar] at hok
          cases hok
    | badUtf8 off =>
        have hne := B.statusEarly bs (.badUtf8 off) hrun (Or.inr ⟨off, rfl⟩)
        obtain ⟨e, hpar⟩ := B.utf8RefusalReplay bs off hrun
        constructor
        · intro h0
          exact absurd h0 hne
        · rintro ⟨rt, hok⟩
          rw [hpar] at hok
          cases hok
    | allocOverflow =>
        exact absurd hrun (alloc_overflow_uninhabited (a := adapterOf bs))
    | allocFail =>
        exact absurd rfl (B.noAlloc bs .allocFail hrun).2
    | staged st =>
        constructor
        · intro h0
          have hacc := (B.statusModel bs st hrun).mp h0
          have hp := B.premises bs st hrun
          obtain ⟨rt, hparse⟩ := modelAccepts_refOk (a := adapterOf bs) hpre hrun
            hp.clean hp.pref hacc
          refine ⟨rt, ?_⟩
          rw [docBytes_staged_eq hrun, bytesOf_adapterOf] at hparse
          exact hparse
        · rintro ⟨rt, hparse⟩
          apply (B.statusModel bs st hrun).mpr
          have hp := B.premises bs st hrun
          have hparse' : ∃ rt : Tape,
              parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt := by
            refine ⟨rt, ?_⟩
            rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
            exact hparse
          by_cases hany : st.anyHi = true
          · exact B.polRefines bs st hrun hany ⟨rt, hparse⟩
          · have hfalse : st.anyHi = false := by
              cases h : st.anyHi with
              | false => rfl
              | true => exact absurd h hany
            exact (modelAccepts_iff_refOk_skip (a := adapterOf bs) hpre hrun
              hp.clean hp.pref hfalse).mpr hparse'

/-- A nonzero producer status is always a reference refusal: the producer's own
header refusal cannot become the public error. -/
theorem noProducerFallback_of_bridge (B : NativeEntryBridge) (bs : ByteArray) :
    (readWord (nativeObject bs) 0 &&& 0xFF).toNat ≠ 0 →
      ∃ e : ParseError, parseBytes Limits.default bs = .error e := by
  intro hne
  have hiff := nativeStatusAgrees_of_bridge B bs
  unfold NativeStatusAgrees StatusAgreesAt at hiff
  have hnr : ¬ ∃ rt : Tape, parseBytes Limits.default bs = .ok rt := by
    intro h
    exact hne (hiff.mpr h)
  cases hp : parseBytes Limits.default bs with
  | ok rt => exact absurd ⟨rt, hp⟩ hnr
  | error e => exact ⟨e, rfl⟩

/-- On a reference success the object has the exact extent, packed words and
decoded token list. The decode is derived from the record inverse, not assumed. -/
theorem nativeTapeOutput_of_bridge (B : NativeEntryBridge) {bs : ByteArray} {rt : Tape}
    (href : parseBytes Limits.default bs = .ok rt) :
    NativeTapeOutput (nativeObject bs) rt := by
  by_cases hlt : Limits.default.maxInput < bs.size
  · have he : parseBytes Limits.default bs = .error .inputTooLong := by
      exact parseRef_inputTooLong Limits.default bs (by simpa using hlt)
    rw [he] at href
    cases href
  · have hfit : bs.size ≤ Limits.default.maxInput := Nat.le_of_not_gt hlt
    have hpre : AdapterPre (adapterOf bs) := adapterPre_adapterOf hfit
    obtain ⟨o, hrun⟩ := B.run bs hfit
    cases o with
    | adapterInputTooLong off =>
        exact absurd hrun (adapter_too_long_excluded (a := adapterOf bs) hpre)
    | adapterCapGuard =>
        exact absurd hrun (adapter_cap_guard_uninhabited (a := adapterOf bs))
    | adapterNoMemory =>
        exact absurd rfl (B.noAlloc bs .adapterNoMemory hrun).1
    | capacityFallback =>
        exact absurd hrun (staging_fallback_excluded (a := adapterOf bs) hpre)
    | stagingInputTooLong off =>
        exact absurd hrun (staging_input_too_long_uninhabited (a := adapterOf bs))
    | byteOrderMark =>
        have hpar : parseBytes Limits.default bs =
            .error (.invalid .byteOrderMark) := by
          have h := byteOrderMark_refuses (a := adapterOf bs) hpre hrun
          rw [show (adapterOf bs).data.take (adapterOf bs).n = (adapterOf bs).data from by
            simp [AdapterInput.n], bytesOf_adapterOf] at h
          exact h
        rw [hpar] at href
        cases href
    | badUtf8 off =>
        obtain ⟨e, hpar⟩ := B.utf8RefusalReplay bs off hrun
        rw [hpar] at href
        cases href
    | allocOverflow =>
        exact absurd hrun (alloc_overflow_uninhabited (a := adapterOf bs))
    | allocFail =>
        exact absurd rfl (B.noAlloc bs .allocFail hrun).2
    | staged st =>
        have hp := B.premises bs st hrun
        have hclean := hp.clean
        have hpref := hp.pref
        have hstat : (readWord (nativeObject bs) 0 &&& 0xFF).toNat = 0 :=
          (nativeStatusAgrees_of_bridge B bs).mpr ⟨rt, href⟩
        have hlayout := B.layout bs st hrun hstat
        have hhref : parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok rt := by
          rw [docBytes_staged_eq hrun, bytesOf_adapterOf]
          exact href
        have hacc : ModelAccepts st := by
          by_cases hany : st.anyHi = true
          · exact B.polRefines bs st hrun hany ⟨rt, href⟩
          · have hfalse : st.anyHi = false := by
              cases h : st.anyHi with
              | false => rfl
              | true => exact absurd h hany
            exact (modelAccepts_iff_refOk_skip (a := adapterOf bs) hpre hrun
              hclean hpref hfalse).mpr ⟨rt, hhref⟩
        have hbody : ReferenceFull.BodyOracle ⟨cfgCovered, stagedBase st⟩ (stagedState st) := by
          by_cases hany : st.anyHi = true
          · intro k hk hcarry hquote
            rcases stagedBody_step_split hclean hk hcarry hquote with hag | hrefuse
            · exact hag.2
            · exact absurd hrefuse (hacc.2 k hk hcarry hquote)
          · have hfalse : st.anyHi = false := by
              cases h : st.anyHi with
              | false => rfl
              | true => exact absurd h hany
            exact bodyOracle_of_stagedBodySafe
              (stagedBodySafe_of_stagedBodyClean hclean
                (stagedBodyNoNoncharacter_of_skip hpref hfalse))
        have hsc := staged_scoredPre (a := adapterOf bs) (st := st)
          (armConfig (dispatchArm st.nxp st.anyHi)) hpre hrun
        have hwalk : (walkFull (stagedEntryInput (armConfig (dispatchArm st.nxp st.anyHi)) st)
            (stagedState st)).res = .ok := by
          simpa [stagedWalk] using hacc.1
        obtain ⟨tape, hparse, htape, hcount, -, -, -⟩ :=
          scored_accept_tape hsc hbody hwalk
        have hparse' : parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape := by
          simpa [stagedEntryInput, stagedBase] using hparse
        have hwalkCount : (stagedWalk st).state.count = tape.tokens.length := by
          simpa [stagedWalk] using hcount
        have hwalkTape : (stagedWalk st).state.tape =
            (stagedState st).tape ++ packedTokens tape.tokens := by
          simpa [stagedWalk] using htape
        have hrt : tape = rt := by
          rw [hhref] at hparse'
          cases hparse'
          rfl
        have hwalkCount' : (stagedWalk st).state.count = rt.tokens.length := by
          rw [hwalkCount, hrt]
        have htapeRt : (stagedWalk st).state.tape = packedTokens rt.tokens := by
          rw [hwalkTape, hrt]
          simp [stagedState]
        refine ⟨?_, ?_, ?_⟩
        · rw [hlayout.1, hwalkCount, hrt]
        · have hpl := hlayout.2
          rw [hwalkCount, hwalkTape, hrt] at hpl
          simpa [stagedState] using hpl
        · exact decode_of_layout hlayout.2 hwalkCount' htapeRt (tape_spans_bounded href)

/-- The two adapter contracts hold under the bridge. -/
theorem nativeEntryContracts_of_bridge (B : NativeEntryBridge) : NativeEntryContracts :=
  { status := fun bs => nativeStatusAgrees_of_bridge B bs
    output := fun _ _ href => nativeTapeOutput_of_bridge B href }

/-- The public target holds at every input under the bridge. -/
theorem publicTarget_of_bridge (B : NativeEntryBridge) : publicTarget :=
  publicTarget_of_native (nativeEntryContracts_of_bridge B)

/-! ## Trace: ordinary success -/

/- The ordinary success at `true`, through the pinned parse, the model walk, the
packed word `packedWord TAG_TRUE 0 4`, the output contract and the zero-status
decode. -/
set_option maxRecDepth 1000000 in
theorem trace_success :
    parseBytes Limits.default adapterTrueBytes = .ok adapterReferenceTrue ∧
      (stagedWalk stTrue).res = .ok ∧ ModelAccepts stTrue ∧
      (stagedWalk stTrue).state.tape = [7 + 4 * 2 ^ 34] ∧
      (stagedWalk stTrue).state.count = 1 ∧
      NativeTapeOutput adapterOutTrue adapterReferenceTrue ∧
      decodeNativeOut Limits.default adapterTrueBytes adapterOutTrue = .ok adapterTrueTape := by
  have hok : (stagedWalk stTrue).res = .ok := by
    simpa [stagedWalk, stTrue, dispatchArm, armConfig] using stTrue_model
  refine ⟨stTrue_ref_true, hok, ⟨hok, ?_⟩, ?_, ?_,
    nativeOutput_witness, decodeOk_witness⟩
  · intro k hk hcarry hquote _
    exact (ReferenceFull.getD_ne_quote_of_all (doc := trueData) (by decide)
      (StagedBodyQuote stTrue k)) (by simpa [stTrue] using hquote)
  · first | with_unfolding_all rfl | with_unfolding_all decide
  · first | with_unfolding_all rfl | with_unfolding_all decide

/-! ## Trace: raw-noncharacter refusal -/

/-- The raw-noncharacter refusal: the reference error and its public pair, the
boundary refusal, the model's non-acceptance, and the policy body's exposed
sink abort and refusal cells at the concrete offsets. -/
theorem trace_policy_refusal :
    (∃ e : Reject,
        parseBytes Limits.default (bytesOf noncharData) = .error (.invalid e) ∧
        pinErrorFull noncharData 5 (.invalid e) =
          some ⟨.invalid, .noncharacter, 1⟩) ∧
      PolicyRefusalBoundary stNoncharacterPol 0 ∧
      ¬ ModelAccepts stNoncharacterPol ∧
      (policyArmBody stagedCfgPol stNoncharacterPol 0 4 0).res = .aborted ∧
      (policyArmBody stagedCfgPol stNoncharacterPol 0 4 0).state.error =
        some ⟨.aborted, .sinkAbort, 1⟩ ∧
      (policyArmBody stagedCfgPol stNoncharacterPol 0 4 0).state.refusal =
        some ⟨TAPE_REJECT_NONCHARACTER, 1⟩ ∧
      adapterOut (policyArmBody stagedCfgPol stNoncharacterPol 0 4 0) =
        some ⟨.invalid, .noncharacter, 1⟩ := by
  have hq0 : ModelFull.epAt (stagedBase stNoncharacterPol) 0 = 0 := by
    with_unfolding_all decide
  have hq1 : ModelFull.epAt (stagedBase stNoncharacterPol) 1 = 4 := by
    with_unfolding_all decide
  have hk : (0 : Nat) < stNoncharacterPol.ep.length := by
    simp [stNoncharacterPol, entryArray_length]
  have hcarry : (alignCarry (docU8 stNoncharacterPol.doc stNoncharacterPol.n)
      (StagedBodyQuote stNoncharacterPol 0)).inside = false := by
    with_unfolding_all decide
  have hquote : stNoncharacterPol.doc.getD (StagedBodyQuote stNoncharacterPol 0) 0 = 0x22 := by
    with_unfolding_all decide
  have hspan : RawSpanOk stNoncharacterPol.doc stNoncharacterPol.n 0 4 := by
    simpa [StagedBodyQuote, StagedBodyClose, hq0, hq1] using
      stNoncharacterPol_clean.span.spanOk 0 hk hcarry hquote
  have hb : ModelFull.bodyVerdict stNoncharacterPol.doc 0 4 = none := by
    simpa [stNoncharacterPol, noncharData] using
      Zjson.ParserProof.StringBytes.model_accepts_raw_noncharacter.1
  have hscan : policyScan stNoncharacterPol.doc 0 4 =
      ⟨true, false, 0, 18446744073709551615⟩ := by
    with_unfolding_all decide
  have habort : policyBodyFull (stagedBase stNoncharacterPol) 0 4 0
      (stagedState stNoncharacterPol) =
        abortOut (stagedState stNoncharacterPol) 0 1 1 := by
    simpa using policyBodyFull_of_noncharacter
      (base := stagedBase stNoncharacterPol) (s := stagedState stNoncharacterPol)
      hspan hb hscan
  have hpol : policyArmBody stagedCfgPol stNoncharacterPol 0 4 0 =
      policyBodyFull (stagedBase stNoncharacterPol) 0 4 0
        (stagedState stNoncharacterPol) := by
    simpa [StagedBodyQuote, StagedBodyClose, hq0, hq1] using
      stagedBody_pol_step (st := stNoncharacterPol) rfl 0
  have hparse : parseBytes Limits.default (bytesOf noncharData) =
      .error (.invalid (.noncharacter 1)) := by
    with_unfolding_all rfl
  refine ⟨⟨.noncharacter 1, hparse, rfl⟩, stNoncharacterPol_exposed, ?_, ?_, ?_, ?_, ?_⟩
  · intro hacc
    exact hacc.2 0 hk hcarry hquote stNoncharacterPol_refuses
  · rw [hpol, habort]
    rfl
  · rw [hpol, habort]
    rfl
  · rw [hpol, habort]
    rfl
  · rw [hpol, habort]
    simp [adapterOut, publicRefusal, exposeNoncharacter, abortOut, TAPE_REJECT_NONCHARACTER]

/-- The native replay of the raw-noncharacter refusal returns the reference
error with the public reason and offset. -/
theorem trace_policy_refusal_native (B : NativeEntryBridge) :
    ∃ e : Reject,
      decodeNativeOut Limits.default (bytesOf noncharData)
          (nativeObject (bytesOf noncharData)) = .error (.invalid e) ∧
        pinErrorFull noncharData 5 (.invalid e) = some ⟨.invalid, .noncharacter, 1⟩ := by
  have hfit : (bytesOf noncharData).size ≤ Limits.default.maxInput := by
    with_unfolding_all decide
  have hpre : AdapterPre (adapterOf (bytesOf noncharData)) := adapterPre_adapterOf hfit
  obtain ⟨o, hrun⟩ := B.run (bytesOf noncharData) hfit
  have hdata : (adapterOf (bytesOf noncharData)).data = noncharData := by
    unfold adapterOf bytesOf
    rw [ByteString.toList_literal]
    with_unfolding_all decide
  have han : (adapterOf (bytesOf noncharData)).n = 5 := by
    unfold AdapterInput.n
    rw [hdata]
    rfl
  have htake : (adapterOf (bytesOf noncharData)).data.take
      (adapterOf (bytesOf noncharData)).n = noncharData := by
    rw [hdata, han]
    rfl
  have hbomFalse : HasBOMB (bytesOf ((adapterOf (bytesOf noncharData)).data.take
      (adapterOf (bytesOf noncharData)).n)) = false := by
    rw [htake]
    with_unfolding_all decide
  have hutfTrue : Zjson.ParserProof.StringBytes.utf8Ok
      ((adapterOf (bytesOf noncharData)).data.take
        (adapterOf (bytesOf noncharData)).n) = true := by
    rw [htake]
    with_unfolding_all decide
  have hparse : parseBytes Limits.default (bytesOf noncharData) =
      .error (.invalid (.noncharacter 1)) := by
    with_unfolding_all rfl
  cases o with
  | adapterInputTooLong off =>
      exact absurd hrun
        (adapter_too_long_excluded (a := adapterOf (bytesOf noncharData)) hpre)
  | adapterCapGuard =>
      exact absurd hrun (adapter_cap_guard_uninhabited
        (a := adapterOf (bytesOf noncharData)))
  | adapterNoMemory =>
      exact absurd rfl (B.noAlloc (bytesOf noncharData) .adapterNoMemory hrun).1
  | capacityFallback =>
      exact absurd hrun
        (staging_fallback_excluded (a := adapterOf (bytesOf noncharData)) hpre)
  | stagingInputTooLong off =>
      exact absurd hrun (staging_input_too_long_uninhabited
        (a := adapterOf (bytesOf noncharData)))
  | byteOrderMark =>
      exfalso
      cases hrun with
      | byteOrderMark h1 h2 h3 h4 h5 =>
          rw [hbomFalse] at h5
          cases h5
  | badUtf8 off =>
      exfalso
      cases hrun with
      | badUtf8 h1 h2 h3 h4 h5 h6 h7 =>
          rw [hutfTrue] at h7
          cases h7
  | allocOverflow =>
      exact absurd hrun (alloc_overflow_uninhabited
        (a := adapterOf (bytesOf noncharData)))
  | allocFail =>
      exact absurd rfl (B.noAlloc (bytesOf noncharData) .allocFail hrun).2
  | staged st =>
      have hs := staged_fields hrun
      have hdoc : st.doc = noncharData := by
        rw [hs.docEq, htake]
      have hn : st.n = 5 := by
        rw [hs.nEq, han]
      have hep : st.ep = entryArray noncharData 5 := by
        rw [hs.epEq, htake, han]
      have hk : (0 : Nat) < st.ep.length := by
        rw [hep, entryArray_length]
        decide
      have hq0 : StagedBodyQuote st 0 = 0 := by
        have hlen : 0 < (stagedBase st).ep.length := by
          rw [stagedBase, hep, entryArray_length]
          decide
        unfold StagedBodyQuote
        rw [ModelFull.epAt_of_lt hlen]
        show st.ep.getD 0 0 = 0
        rw [hep]
        with_unfolding_all decide
      have hq1 : StagedBodyClose st 0 = 4 := by
        have hlen : 0 + 1 < (stagedBase st).ep.length := by
          rw [stagedBase, hep, entryArray_length]
          decide
        unfold StagedBodyClose
        rw [ModelFull.epAt_of_lt hlen]
        show st.ep.getD 1 0 = 4
        rw [hep]
        with_unfolding_all decide
      have hcarry : (alignCarry (docU8 st.doc st.n) (StagedBodyQuote st 0)).inside = false := by
        rw [hdoc, hn, hq0]
        with_unfolding_all decide
      have hquote : st.doc.getD (StagedBodyQuote st 0) 0 = 0x22 := by
        rw [hdoc, hq0]
        with_unfolding_all decide
      have hspanPol : RawSpanOk stNoncharacterPol.doc stNoncharacterPol.n 0 4 := by
        have hq0' : ModelFull.epAt (stagedBase stNoncharacterPol) 0 = 0 := by
          with_unfolding_all decide
        have hq1' : ModelFull.epAt (stagedBase stNoncharacterPol) 1 = 4 := by
          with_unfolding_all decide
        simpa [hq0', hq1'] using
          stNoncharacterPol_clean.span.spanOk 0
            (by simp [stNoncharacterPol, entryArray_length])
            (by with_unfolding_all decide)
            (by with_unfolding_all decide)
      have hspan : RawSpanOk st.doc st.n 0 4 := by
        rw [hdoc, hn]
        exact hspanPol
      have hb : ModelFull.bodyVerdict st.doc 0 4 = none := by
        rw [hdoc]
        simpa [noncharData] using
          Zjson.ParserProof.StringBytes.model_accepts_raw_noncharacter.1
      have hscan : policyScan st.doc 0 4 =
          ⟨true, false, 0, 18446744073709551615⟩ := by
        rw [hdoc]
        with_unfolding_all decide
      have hrefuse : StagedBodyStepRefuses st 0 := by
        unfold StagedBodyStepRefuses
        rw [hq0, hq1]
        refine ⟨hb, 0, false, 18446744073709551615, hscan, ?_, ?_, ?_, ?_⟩
        · simpa using policyBodyFull_of_noncharacter
            (base := stagedBase st) (s := stagedState st) hspan hb hscan
        · rw [policyBodyFull_of_noncharacter
            (base := stagedBase st) (s := stagedState st) hspan hb hscan]
          rfl
        · rw [policyBodyFull_of_noncharacter
            (base := stagedBase st) (s := stagedState st) hspan hb hscan]
          rfl
        · refine ⟨.noncharacter 0, ?_⟩
          have hsc := noncharacter_pol_witness.2.2.2.2.2
          have hdocview : StringBody.docView st.doc st.n = StringBody.docView noncharData 5 := by
            simp [StringBody.docView, hdoc, hn, noncharData]
          rw [hdocview]
          simpa [stNoncharacterPol, noncharData, hq0] using hsc
      have hnot : ¬ ModelAccepts st := by
        intro hacc
        exact hacc.2 0 hk hcarry hquote hrefuse
      have hstatus : (readWord (nativeObject (bytesOf noncharData)) 0 &&& 0xFF).toNat ≠ 0 := by
        intro h0
        exact hnot ((B.statusModel (bytesOf noncharData) st hrun).mp h0)
      refine ⟨.noncharacter 1, ?_, rfl⟩
      exact decodeNativeOut_error_of_status hstatus hparse

/-! ## Axiom census -/

#print axioms bytesOf_adapterOf
#print axioms docBytes_staged_eq
#print axioms adapterPre_adapterOf
#print axioms WalkEntryPremises.toStagedEntryPremises
#print axioms StagedEntryPremises.toWalkEntryPremises
#print axioms stagedEntryPremises_iff
#print axioms stEntryPremises_true
#print axioms walkEntryOutcome_true
#print axioms bridgeFields_complete
#print axioms bridgeFields_named
#print axioms bridgeFields_pinned
#print axioms packedWord_add
#print axioms packedWord_and
#print axioms packedWord_div4
#print axioms packedWord_div34
#print axioms packedWord_lt_two_pow_64
#print axioms recKind_ofNat
#print axioms recStart_ofNat
#print axioms recStop_ofNat
#print axioms recKind_packedWord
#print axioms recStart_packedWord
#print axioms recStop_packedWord
#print axioms recordToken_packedToken
#print axioms recordToken_packedTokens
#print axioms checkSpans_bounds
#print axioms tape_spans_bounded
#print axioms modelAccepts_refOk
#print axioms modelAccepts_iff_refOk_skip
#print axioms nativeStatusAgrees_of_bridge
#print axioms noProducerFallback_of_bridge
#print axioms nativeTapeOutput_of_bridge
#print axioms nativeEntryContracts_of_bridge
#print axioms publicTarget_of_bridge
#print axioms trace_success
#print axioms trace_policy_refusal
#print axioms trace_policy_refusal_native

end Zjson.ReleaseFast.Public
