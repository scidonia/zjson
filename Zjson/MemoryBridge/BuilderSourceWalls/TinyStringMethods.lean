/-
Source methods `Tiny.string` and `Tiny.escapedString` for the bounded tiny
builder (`python/src/zigolean_tiny_ext.zig:221-266` and `:273-388`).

The total models below follow the source control flow: quote closing with
ASCII versus UTF-8 tracking, control-byte rejection, escape delegation,
keyed ASCII lookup/retain/store, the non-ASCII `newUnicodeKnown` branch, the
escaped-string prefix scan, escape decoding including `hex4At`, surrogate
pairs and noncharacters, and closing-quote conversion through
`newUnicodeFromCodes`.  Every fallback path returns the input state with the
source `.fallback` error.
-/
import Zjson.MemoryBridge.BuilderSourceWalls.TinySourceBoundary
import Zjson.MemoryBridge.BuilderSourceWalls.TinyHelperDenotations
import Zjson.MemoryBridge.TinyCoreClient
import Zjson.MemoryBridge.TinyKeyCache
import Zjson.MemoryBridge.TinySlots
import Zjson.MemoryBridge.Utf8Strict
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.MemoryBridge.BuilderSourceContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.MemoryBridge

open Zjson.CPython
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.ParserProof.FusedRefinement

/-! ## String scan helpers -/

/-- The source byte slice `body = d + body_start` of length `len`. -/
def tinyStringBytesFrom (bytes : Nat → UInt8) (start len : Nat) : List UInt8 :=
  (List.range len).map (fun k => bytes (start + k))

/-- The result of scanning the `Tiny.string` body from `start + 1`. -/
inductive TinyStringScanOutcome where
  | fallback
  | close (i : Nat) (high : Bool) (nchars maxchar : Nat)
  | escape (escFrom maxchar : Nat)
deriving Repr

/-- Fuel-indexed `Tiny.string` body scan (`zigolean_tiny_ext.zig:225-265`). -/
def tinyStringScanAux (bytes : Nat → UInt8) (n : Nat) :
    Nat → Nat → Bool → Nat → Nat → TinyStringScanOutcome
  | 0, _i, _high, _nchars, _maxchar => .fallback
  | fuel + 1, i, high, nchars, maxchar =>
      if i < n then
        let c := bytes i
        if c = 0x22 then .close i high nchars maxchar
        else if c < 0x20 then .fallback
        else if c = 0x5C then .escape i maxchar
        else if c < 0x80 then
          tinyStringScanAux bytes n fuel (i + 1) high (nchars + 1) maxchar
        else
          match utf8StepStrictDenote bytes i n with
          | none => .fallback
          | some (cp, sl) =>
              if tinyIsNoncharacter cp = true then .fallback
              else
                tinyStringScanAux bytes n fuel (i + sl) true (nchars + 1)
                  (Nat.max maxchar cp)
      else .fallback

/-- The result of the `Tiny.escapedString` prefix code buffer. -/
def tinyEscapedPrefixAux (bytes : Nat → UInt8) (n : Nat) :
    Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, k, escFrom, acc => if k < escFrom then none else some acc
  | fuel + 1, k, escFrom, acc =>
      if k < escFrom then
        let c := bytes k
        if c < 0x80 then
          tinyEscapedPrefixAux bytes n fuel (k + 1) escFrom (acc ++ [c.toNat])
        else
          match utf8StepStrictDenote bytes k n with
          | none => none
          | some (cp, sl) =>
              if tinyIsNoncharacter cp = true then none
              else tinyEscapedPrefixAux bytes n fuel (k + sl) escFrom (acc ++ [cp])
      else some acc

/-- The `Tiny.escapedString` prefix scan from `start + 1` to `escFrom`
(`zigolean_tiny_ext.zig:283-298`). -/
def tinyEscapedPrefix (bytes : Nat → UInt8) (n start escFrom : Nat) :
    Option (List Nat) :=
  let k0 := start + 1
  tinyEscapedPrefixAux bytes n (escFrom - k0 + 1) k0 escFrom []

/-- Decode one escape sequence beginning at the escape character `j`
(`zigolean_tiny_ext.zig:326-382`), returning the code point and the position
after the sequence. -/
def tinyEscapedEscapeDecode (bytes : Nat → UInt8) (n j : Nat) :
    Option (Nat × Nat) :=
  if j ≥ n then none
  else
    let e := bytes j
    if e = 0x22 then some (0x22, j + 1)
    else if e = 0x5C then some (0x5C, j + 1)
    else if e = 0x2F then some (0x2F, j + 1)
    else if e = 0x62 then some (0x08, j + 1)
    else if e = 0x66 then some (0x0C, j + 1)
    else if e = 0x6E then some (0x0A, j + 1)
    else if e = 0x72 then some (0x0D, j + 1)
    else if e = 0x74 then some (0x09, j + 1)
    else if e = 0x75 then
      if j + 4 ≥ n then none
      else
        match tinyHex4At bytes (j + 1) with
        | none => none
        | some u =>
            if 0xD800 ≤ u ∧ u ≤ 0xDFFF then
              if 0xDC00 ≤ u then none
              else if j + 6 ≥ n then none
              else if bytes (j + 5) ≠ 0x5C ∨ bytes (j + 6) ≠ 0x75 then none
              else if j + 10 ≥ n then none
              else
                match tinyHex4At bytes (j + 7) with
                | none => none
                | some lo =>
                    if lo < 0xDC00 ∨ 0xDFFF < lo then none
                    else
                      let combined :=
                        0x10000 + Nat.shiftLeft (u - 0xD800) 10 + (lo - 0xDC00)
                      if tinyIsNoncharacter combined = true then none
                      else some (combined, j + 11)
            else
              if tinyIsNoncharacter u = true then none
              else some (u, j + 5)
    else none

/-- The result of scanning the `Tiny.escapedString` body from `escFrom`. -/
inductive TinyEscapedBodyOutcome where
  | fallback
  | close (i : Nat) (codes : List Nat) (maxchar : Nat)
deriving Repr

/-- Fuel-indexed `Tiny.escapedString` body scan (`zigolean_tiny_ext.zig:299-387`). -/
def tinyEscapedBodyAux (bytes : Nat → UInt8) (n : Nat) :
    Nat → Nat → Nat → List Nat → TinyEscapedBodyOutcome
  | 0, _i, _maxchar, _codes => .fallback
  | fuel + 1, i, maxchar, codes =>
      if i < n then
        let c := bytes i
        if c = 0x22 then .close i codes maxchar
        else if c < 0x20 then .fallback
        else if c ≠ 0x5C then
          if c < 0x80 then
            tinyEscapedBodyAux bytes n fuel (i + 1) maxchar
              (codes ++ [c.toNat])
          else
            match utf8StepStrictDenote bytes i n with
            | none => .fallback
            | some (cp, sl) =>
                if tinyIsNoncharacter cp = true then .fallback
                else
                  tinyEscapedBodyAux bytes n fuel (i + sl)
                    (Nat.max maxchar cp) (codes ++ [cp])
        else
          match tinyEscapedEscapeDecode bytes n (i + 1) with
          | none => .fallback
          | some (cp, next) =>
              tinyEscapedBodyAux bytes n fuel next (Nat.max maxchar cp)
                (codes ++ [cp])
      else .fallback

/-! ## Source method steps -/

/-- The `Tiny.escapedString` source step
(`python/src/zigolean_tiny_ext.zig:273-388`). -/
def tinyEscapedStringStepDef (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E) (start escFrom maxchar0 : Nat)
    (ks : TinyKeyClientState) : TinyResult ObjId × TinyKeyClientState :=
  let st0 := ks.st
  let bytes := st0.cur.bytes
  let n := st0.cur.n
  match tinyEscapedPrefix bytes n start escFrom with
  | none => (.error .fallback, ks)
  | some pref =>
      match tinyEscapedBodyAux bytes n (n - escFrom + 1) escFrom maxchar0 pref with
      | .fallback => (.error .fallback, ks)
      | .close i codes maxchar =>
          let ks' := { ks with st := { st0 with
            cur := { st0.cur with i := i + 1 } } }
          match ops.newUnicodeFromCodes ks' codes codes.length maxchar with
          | (.ok o, ks'') => (.ok o, ks'')
          | (.error f, ks'') => (.error (.fail f), ks'')

def tinyEscapedStringStep (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E) (start escFrom maxchar0 : Nat) :
    TinyKeyClientState → TinyResult ObjId × TinyKeyClientState :=
  tinyEscapedStringStepDef S E ops start escFrom maxchar0

/-- The `Tiny.string` source step
(`python/src/zigolean_tiny_ext.zig:221-266`). -/
def tinyStringStepDef (S : Singletons) (E : Env)
    (ops : TinyConstructorOps S E) (isKey : Bool)
    (ks : TinyKeyClientState) : TinyResult ObjId × TinyKeyClientState :=
  let st0 := ks.st
  let bytes := st0.cur.bytes
  let n := st0.cur.n
  let start := st0.cur.i
  match tinyStringScanAux bytes n (n - (start + 1) + 1) (start + 1)
      false 0 0 with
  | .fallback => (.error .fallback, ks)
  | .escape escFrom maxchar =>
      tinyEscapedStringStepDef S E ops start escFrom maxchar ks
  | .close i high nchars maxchar =>
      let bodyStart := start + 1
      let len := i - bodyStart
      let body := tinyStringBytesFrom bytes bodyStart len
      let ks' := { ks with st := { st0 with
        cur := { st0.cur with i := i + 1 } } }
      if !high then
        tinyStringKeyedAsciiStep ops.newAscii isKey body len ks'
      else
        match ops.newUnicodeKnown ks' body len nchars maxchar with
        | (.ok o, ks'') => (.ok o, ks'')
        | (.error f, ks'') => (.error (.fail f), ks'')

def tinyStringStep (S : Singletons) (E : Env) (ops : TinyConstructorOps S E)
    (isKey : Bool) : TinyKeyClientState → TinyResult ObjId × TinyKeyClientState :=
  tinyStringStepDef S E ops isKey

/-! ## Private string-scan and constructor facts -/

private theorem tinyKey_kc_ids_le_owned {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = []) (x : ObjId) :
    ks.kc.ids.occurs x ≤ ks.st.inv.owned.occurs x := by
  have h := hinv.combined x
  rw [hitems] at h
  have hz : (slotIds ([] : List (Option ObjId))).occurs x = 0 := rfl
  rw [hz, Nat.zero_add] at h
  exact h

private theorem tinyMethodErrPost_self {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = []) (herr : ks.st.inv.err = none)
    {e : TinySourceError} (he : e = .fallback ∨ ∃ f : Fail, e = .fail f) :
    TinyMethodErrPost S m0 ks e ks := by
  unfold TinyMethodErrPost
  refine ⟨hinv, rfl, rfl, rfl, rfl, hitems, rfl, ?_, ?_, he⟩
  · intro x
    rfl
  · simp [Invocation.errRefs, herr]

private theorem tinyUnicodeNewContent_err {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg}
    {o : ObjId} {st : PyStr}
    (h : TinyUnicodeNewContent E s t size maxchar r out o st) :
    t.err = s.err := by
  unfold TinyUnicodeNewContent at h
  rw [h.state]
  rfl

private theorem tinyUnicodeNewContent_fresh_not_errRefs
    {S : Singletons} {E : Env} {s t : Invocation}
    {size maxchar : Int} {r : ApiResult} {out : List Arg}
    {o : ObjId} {st : PyStr}
    (hs : Invocation.MultiSafe S s)
    (h : TinyUnicodeNewContent E s t size maxchar r out o st) :
    o ∉ t.errRefs := by
  unfold TinyUnicodeNewContent at h
  have hstate : t = s.alloc o (.str st) := h.state
  have hfresh : o ∉ s.heap.objects := h.freshHeap
  rw [hstate]
  have herrRefs : (s.alloc o (.str st)).errRefs = s.errRefs := rfl
  rw [herrRefs]
  intro ho
  have hlive := Invocation.errRefs_live_of_exceptionRefsLive hs.2.1 o ho
  have hmem : o ∈ s.heap.objects := by
    unfold Heap.live at hlive
    cases hl : s.heap.lookup o with
    | none =>
        rw [hl] at hlive
        simp at hlive
    | some c =>
        exact List.mem_map_of_mem (f := fun p => p.1) (Heap.mem_of_lookup hl)
  exact hfresh hmem

private theorem tinyUnicodeNewErr_post {E : Env} {s t : Invocation}
    {a b : Int} {r : ApiResult} {out : List Arg} {e : PyErr}
    (h : (unicodeNew E).postErr s [.num a, .num b] r out e t) :
    t.owned = s.owned ∧ t.errRefs = [] := by
  unfold unicodeNew at h
  dsimp only at h
  obtain ⟨-, -, he, ht⟩ := h
  subst he
  constructor
  · rw [ht]
    rfl
  · rw [ht]
    simp [Invocation.raise, Invocation.errRefs]

private theorem tinyNewAscii_ok_facts {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ks' : TinyKeyClientState} {bytes : List UInt8}
    {len : Nat} {k : ObjId}
    (hinv : TinyKeyInvariant S m0 ks)
    (h : ops.newAscii ks bytes len = (.ok k, ks')) :
    TinyKeyInvariant S m0 ks' ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
      ks'.st.inv.err = ks.st.inv.err ∧
      ks'.st.inv.heap.live k = true ∧ k ∉ ks'.st.inv.errRefs ∧
      (∀ x : ObjId, ks'.st.inv.owned.occurs x =
        ks.st.inv.owned.occurs x + (if x = k then 1 else 0)) := by
  obtain ⟨hok, rest⟩ :=
    hspec.newAscii_ok (m0 := m0) (ks := ks) (ks' := ks')
      (bytes := bytes) (len := len) (k := k) hinv h
  obtain ⟨out, rest1⟩ := rest
  obtain ⟨st, hcontent, -, -⟩ := rest1
  unfold TinyConstructorOkFrame at hok
  rcases hok with ⟨hKF, hitems, howned⟩
  unfold TinyKeyFrame at hKF
  rcases hKF with ⟨hInv', hmem, hdoc, hcur, hcodes, hkc⟩
  unfold TinyOwnedResult at howned
  rcases howned with ⟨hms, hoccK, hoccOther⟩
  have herrEq : ks'.st.inv.err = ks.st.inv.err :=
    tinyUnicodeNewContent_err hcontent
  have herrObj : k ∉ ks'.st.inv.errRefs :=
    tinyUnicodeNewContent_fresh_not_errRefs hinv.tiny.multiSafe hcontent
  have hoccPos : 0 < ks'.st.inv.owned.occurs k := by
    rw [hoccK]
    omega
  have hmemOwn : k ∈ ks'.st.inv.owned := mem_of_occurs_pos_local hoccPos
  have hlive : ks'.st.inv.heap.live k = true :=
    List.all_eq_true.mp hms.2.2.1 k hmemOwn
  have hoccAll : ∀ x : ObjId, ks'.st.inv.owned.occurs x =
      ks.st.inv.owned.occurs x + (if x = k then 1 else 0) := by
    intro x
    by_cases hx : x = k
    · subst x
      rw [hoccK]
      simp
    · rw [hoccOther x hx]
      simp [hx]
  exact ⟨hInv', hmem, hdoc, hcur, hitems, hcodes, hkc, herrEq, hlive,
    herrObj, hoccAll⟩

private theorem tinyNewAscii_err_facts {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ks' : TinyKeyClientState} {bytes : List UInt8}
    {len : Nat} {f : Fail}
    (hinv : TinyKeyInvariant S m0 ks)
    (h : ops.newAscii ks bytes len = (.error f, ks')) :
    f = .pyError ∧ TinyKeyInvariant S m0 ks' ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
      ks'.st.inv.owned = ks.st.inv.owned ∧ ks'.st.inv.errRefs = [] := by
  obtain ⟨hfpy, hframe, rest⟩ :=
    hspec.newAscii_err (m0 := m0) (ks := ks) (ks' := ks')
      (bytes := bytes) (len := len) (f := f) hinv h
  obtain ⟨out, rest1⟩ := rest
  obtain ⟨e0, hpostErr⟩ := rest1
  unfold TinyConstructorErrFrame at hframe
  rcases hframe with ⟨hKF, hitemsEq⟩
  unfold TinyKeyFrame at hKF
  rcases hKF with ⟨hInv', hmem, hdoc, hcur, hcodes, hkc⟩
  have hpost := tinyUnicodeNewErr_post (E := E) (a := (len : Int))
    (b := (0x7F : Int)) hpostErr
  exact ⟨hfpy, hInv', hmem, hdoc, hcur, hitemsEq, hcodes, hkc,
    hpost.1, hpost.2⟩

private theorem tinyNewUnicodeKnown_ok_facts {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ks' : TinyKeyClientState} {bytes : List UInt8}
    {len nchars maxchar : Nat} {k : ObjId}
    (hinv : TinyKeyInvariant S m0 ks)
    (h : ops.newUnicodeKnown ks bytes len nchars maxchar = (.ok k, ks')) :
    TinyKeyInvariant S m0 ks' ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
      ks'.st.inv.err = ks.st.inv.err ∧
      ks'.st.inv.heap.live k = true ∧ k ∉ ks'.st.inv.errRefs ∧
      (∀ x : ObjId, ks'.st.inv.owned.occurs x =
        ks.st.inv.owned.occurs x + (if x = k then 1 else 0)) := by
  obtain ⟨hok, rest⟩ :=
    hspec.newUnicodeKnown_ok (m0 := m0) (ks := ks) (ks' := ks')
      (bytes := bytes) (len := len) (nchars := nchars)
      (maxchar := maxchar) (k := k) hinv h
  obtain ⟨out, rest1⟩ := rest
  obtain ⟨st, hdisj⟩ := rest1
  unfold TinyConstructorOkFrame at hok
  rcases hok with ⟨hKF, hitems, howned⟩
  unfold TinyKeyFrame at hKF
  rcases hKF with ⟨hInv', hmem, hdoc, hcur, hcodes, hkc⟩
  unfold TinyOwnedResult at howned
  rcases howned with ⟨hms, hoccK, hoccOther⟩
  have herrEq : ks'.st.inv.err = ks.st.inv.err := by
    rcases hdisj with ⟨-, hc, -, -⟩ | ⟨-, hc, -, -⟩
    · exact tinyUnicodeNewContent_err hc
    · exact tinyUnicodeNewContent_err hc
  have herrObj : k ∉ ks'.st.inv.errRefs := by
    rcases hdisj with ⟨-, hc, -, -⟩ | ⟨-, hc, -, -⟩
    · exact tinyUnicodeNewContent_fresh_not_errRefs hinv.tiny.multiSafe hc
    · exact tinyUnicodeNewContent_fresh_not_errRefs hinv.tiny.multiSafe hc
  have hoccPos : 0 < ks'.st.inv.owned.occurs k := by
    rw [hoccK]
    omega
  have hmemOwn : k ∈ ks'.st.inv.owned := mem_of_occurs_pos_local hoccPos
  have hlive : ks'.st.inv.heap.live k = true :=
    List.all_eq_true.mp hms.2.2.1 k hmemOwn
  have hoccAll : ∀ x : ObjId, ks'.st.inv.owned.occurs x =
      ks.st.inv.owned.occurs x + (if x = k then 1 else 0) := by
    intro x
    by_cases hx : x = k
    · subst x
      rw [hoccK]
      simp
    · rw [hoccOther x hx]
      simp [hx]
  exact ⟨hInv', hmem, hdoc, hcur, hitems, hcodes, hkc, herrEq, hlive,
    herrObj, hoccAll⟩

private theorem tinyNewUnicodeKnown_err_facts {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E} (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks ks' : TinyKeyClientState} {bytes : List UInt8}
    {len nchars maxchar : Nat} {f : Fail}
    (hinv : TinyKeyInvariant S m0 ks)
    (h : ops.newUnicodeKnown ks bytes len nchars maxchar = (.error f, ks')) :
    f = .pyError ∧ TinyKeyInvariant S m0 ks' ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes ∧ ks'.kc = ks.kc ∧
      ks'.st.inv.owned = ks.st.inv.owned ∧ ks'.st.inv.errRefs = [] := by
  obtain ⟨hfpy, hframe, hdisj⟩ :=
    hspec.newUnicodeKnown_err (m0 := m0) (ks := ks) (ks' := ks')
      (bytes := bytes) (len := len) (nchars := nchars)
      (maxchar := maxchar) (f := f) hinv h
  unfold TinyConstructorErrFrame at hframe
  rcases hframe with ⟨hKF, hitemsEq⟩
  unfold TinyKeyFrame at hKF
  rcases hKF with ⟨hInv', hmem, hdoc, hcur, hcodes, hkc⟩
  have hpost : ks'.st.inv.owned = ks.st.inv.owned ∧
      ks'.st.inv.errRefs = [] := by
    rcases hdisj with ⟨-, rest⟩ | ⟨-, rest⟩
    · obtain ⟨out, rest1⟩ := rest
      obtain ⟨e0, hpe⟩ := rest1
      exact tinyUnicodeNewErr_post (E := E) (a := (len : Int))
        (b := (0x7F : Int)) hpe
    · obtain ⟨out, rest1⟩ := rest
      obtain ⟨e0, hpe⟩ := rest1
      exact tinyUnicodeNewErr_post (E := E) (a := (nchars : Int))
        (b := (unicodeWidthC maxchar : Int)) hpe
  exact ⟨hfpy, hInv', hmem, hdoc, hcur, hitemsEq, hcodes, hkc,
    hpost.1, hpost.2⟩

private theorem tinyStringBytesFrom_length (bytes : Nat → UInt8)
    (start len : Nat) :
    (tinyStringBytesFrom bytes start len).length = len := by
  unfold tinyStringBytesFrom
  simp

private theorem tinyEscapedEscapeDecode_next_gt (bytes : Nat → UInt8)
    (n j : Nat) {cp next : Nat}
    (h : tinyEscapedEscapeDecode bytes n j = some (cp, next)) :
    j < next := by
  unfold tinyEscapedEscapeDecode at h
  by_cases hjn : j ≥ n
  · rw [if_pos hjn] at h
    cases h
  · rw [if_neg hjn] at h
    try dsimp only at h
    by_cases hb0 : bytes j = 0x22
    · rw [if_pos hb0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, hnext⟩
      omega
    · rw [if_neg hb0] at h
      by_cases hb1 : bytes j = 0x5C
      · rw [if_pos hb1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, hnext⟩
        omega
      · rw [if_neg hb1] at h
        by_cases hb2 : bytes j = 0x2F
        · rw [if_pos hb2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, hnext⟩
          omega
        · rw [if_neg hb2] at h
          by_cases hb3 : bytes j = 0x62
          · rw [if_pos hb3] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, hnext⟩
            omega
          · rw [if_neg hb3] at h
            by_cases hb4 : bytes j = 0x66
            · rw [if_pos hb4] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, hnext⟩
              omega
            · rw [if_neg hb4] at h
              by_cases hb5 : bytes j = 0x6E
              · rw [if_pos hb5] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨_, hnext⟩
                omega
              · rw [if_neg hb5] at h
                by_cases hb6 : bytes j = 0x72
                · rw [if_pos hb6] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, hnext⟩
                  omega
                · rw [if_neg hb6] at h
                  by_cases hb7 : bytes j = 0x74
                  · rw [if_pos hb7] at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨_, hnext⟩
                    omega
                  · rw [if_neg hb7] at h
                    by_cases hb8 : bytes j = 0x75
                    · rw [if_pos hb8] at h
                      by_cases h4 : j + 4 ≥ n
                      · rw [if_pos h4] at h
                        cases h
                      · rw [if_neg h4] at h
                        cases hhex : tinyHex4At bytes (j + 1) with
                        | none =>
                            rw [hhex] at h
                            dsimp only at h
                            cases h
                        | some u =>
                            rw [hhex] at h
                            dsimp only at h
                            by_cases hsur : 0xD800 ≤ u ∧ u ≤ 0xDFFF
                            · rw [if_pos hsur] at h
                              by_cases hdc : 0xDC00 ≤ u
                              · rw [if_pos hdc] at h
                                cases h
                              · rw [if_neg hdc] at h
                                by_cases h6 : j + 6 ≥ n
                                · rw [if_pos h6] at h
                                  cases h
                                · rw [if_neg h6] at h
                                  by_cases hbs :
                                      bytes (j + 5) ≠ 0x5C ∨ bytes (j + 6) ≠ 0x75
                                  · rw [if_pos hbs] at h
                                    cases h
                                  · rw [if_neg hbs] at h
                                    by_cases h10 : j + 10 ≥ n
                                    · rw [if_pos h10] at h
                                      cases h
                                    · rw [if_neg h10] at h
                                      cases hhex2 : tinyHex4At bytes (j + 7) with
                                      | none =>
                                          rw [hhex2] at h
                                          dsimp only at h
                                          cases h
                                      | some lo =>
                                          rw [hhex2] at h
                                          dsimp only at h
                                          by_cases hlor :
                                            lo < 0xDC00 ∨ 0xDFFF < lo
                                          · rw [if_pos hlor] at h
                                            cases h
                                          · rw [if_neg hlor] at h
                                            try dsimp only at h
                                            by_cases hnc :
                                                tinyIsNoncharacter
                                                  (0x10000 +
                                                    Nat.shiftLeft (u - 0xD800) 10 +
                                                    (lo - 0xDC00)) = true
                                            · rw [if_pos hnc] at h
                                              cases h
                                            · rw [if_neg hnc] at h
                                              simp only [Option.some.injEq,
                                                Prod.mk.injEq] at h
                                              rcases h with ⟨_, hnext⟩
                                              omega
                            · rw [if_neg hsur] at h
                              by_cases hnc : tinyIsNoncharacter u = true
                              · rw [if_pos hnc] at h
                                cases h
                              · rw [if_neg hnc] at h
                                simp only [Option.some.injEq,
                                  Prod.mk.injEq] at h
                                rcases h with ⟨_, hnext⟩
                                omega
                    · rw [if_neg hb8] at h
                      cases h

private theorem tinyEscapedBodyAux_close_bounds (bytes : Nat → UInt8)
    (n : Nat) :
    ∀ (fuel i maxchar : Nat) (codes : List Nat) (j : Nat)
      (codes' : List Nat) (m : Nat),
      tinyEscapedBodyAux bytes n fuel i maxchar codes =
        .close j codes' m →
        i ≤ j ∧ j < n := by
  intro fuel
  induction fuel with
  | zero =>
      intro i maxchar codes j codes' m h
      simp [tinyEscapedBodyAux] at h
  | succ fuel ih =>
      intro i maxchar codes j codes' m h
      simp only [tinyEscapedBodyAux] at h
      by_cases hi : i < n
      · rw [if_pos hi] at h
        by_cases hq : bytes i = 0x22
        · rw [if_pos hq] at h
          cases h
          exact ⟨Nat.le_refl i, hi⟩
        · rw [if_neg hq] at h
          by_cases hctl : bytes i < 0x20
          · rw [if_pos hctl] at h
            cases h
          · rw [if_neg hctl] at h
            by_cases hbs : bytes i = 0x5C
            · have hne : ¬ bytes i ≠ 0x5C := fun hn => hn hbs
              rw [if_neg hne] at h
              cases hd : tinyEscapedEscapeDecode bytes n (i + 1) with
              | none =>
                  rw [hd] at h
                  cases h
              | some p =>
                  rcases p with ⟨cp, next⟩
                  rw [hd] at h
                  dsimp only at h
                  have hgt := tinyEscapedEscapeDecode_next_gt bytes n
                    (i + 1) hd
                  have hrec := ih next (Nat.max maxchar cp)
                    (codes ++ [cp]) j codes' m h
                  exact ⟨by omega, hrec.2⟩
            · have hne : bytes i ≠ 0x5C := hbs
              rw [if_pos hne] at h
              by_cases hlt : bytes i < 0x80
              · rw [if_pos hlt] at h
                have hrec := ih (i + 1) maxchar (codes ++ [(bytes i).toNat])
                  j codes' m h
                exact ⟨by omega, hrec.2⟩
              · rw [if_neg hlt] at h
                cases hstep : utf8StepStrictDenote bytes i n with
                | none =>
                    rw [hstep] at h
                    cases h
                | some q =>
                    rcases q with ⟨cp, sl⟩
                    rw [hstep] at h
                    dsimp only at h
                    by_cases hnc : tinyIsNoncharacter cp = true
                    · rw [if_pos hnc] at h
                      cases h
                    · rw [if_neg hnc] at h
                      have hrec := ih (i + sl) (Nat.max maxchar cp)
                        (codes ++ [cp]) j codes' m h
                      exact ⟨by omega, hrec.2⟩
      · rw [if_neg hi] at h
        cases h

private theorem tinyStringScanAux_close_bounds (bytes : Nat → UInt8)
    (n : Nat) :
    ∀ (fuel i : Nat) (high : Bool) (nchars maxchar : Nat)
      (j : Nat) (high' : Bool) (nchars' maxchar' : Nat),
      tinyStringScanAux bytes n fuel i high nchars maxchar =
        .close j high' nchars' maxchar' →
        i ≤ j ∧ j < n := by
  intro fuel
  induction fuel with
  | zero =>
      intro i high nchars maxchar j high' nchars' maxchar' h
      simp [tinyStringScanAux] at h
  | succ fuel ih =>
      intro i high nchars maxchar j high' nchars' maxchar' h
      simp only [tinyStringScanAux] at h
      by_cases hi : i < n
      · rw [if_pos hi] at h
        by_cases hq : bytes i = 0x22
        · rw [if_pos hq] at h
          cases h
          exact ⟨Nat.le_refl i, hi⟩
        · rw [if_neg hq] at h
          by_cases hctl : bytes i < 0x20
          · rw [if_pos hctl] at h
            cases h
          · rw [if_neg hctl] at h
            by_cases hbs : bytes i = 0x5C
            · rw [if_pos hbs] at h
              cases h
            · rw [if_neg hbs] at h
              by_cases hlt : bytes i < 0x80
              · rw [if_pos hlt] at h
                have hrec := ih (i + 1) high (nchars + 1) maxchar
                  j high' nchars' maxchar' h
                exact ⟨by omega, hrec.2⟩
              · rw [if_neg hlt] at h
                cases hstep : utf8StepStrictDenote bytes i n with
                | none =>
                    rw [hstep] at h
                    cases h
                | some q =>
                    rcases q with ⟨cp, sl⟩
                    rw [hstep] at h
                    dsimp only at h
                    by_cases hnc : tinyIsNoncharacter cp = true
                    · rw [if_pos hnc] at h
                      cases h
                    · rw [if_neg hnc] at h
                      have hrec := ih (i + sl) true (nchars + 1)
                        (Nat.max maxchar cp) j high' nchars' maxchar' h
                      exact ⟨by omega, hrec.2⟩
      · rw [if_neg hi] at h
        cases h

private theorem tinyStringScanAux_escape_bounds (bytes : Nat → UInt8)
    (n : Nat) :
    ∀ (fuel i : Nat) (high : Bool) (nchars maxchar : Nat)
      (escFrom mc : Nat),
      tinyStringScanAux bytes n fuel i high nchars maxchar =
        .escape escFrom mc →
        i ≤ escFrom ∧ escFrom < n := by
  intro fuel
  induction fuel with
  | zero =>
      intro i high nchars maxchar escFrom mc h
      simp [tinyStringScanAux] at h
  | succ fuel ih =>
      intro i high nchars maxchar escFrom mc h
      simp only [tinyStringScanAux] at h
      by_cases hi : i < n
      · rw [if_pos hi] at h
        by_cases hq : bytes i = 0x22
        · rw [if_pos hq] at h
          cases h
        · rw [if_neg hq] at h
          by_cases hctl : bytes i < 0x20
          · rw [if_pos hctl] at h
            cases h
          · rw [if_neg hctl] at h
            by_cases hbs : bytes i = 0x5C
            · rw [if_pos hbs] at h
              cases h
              exact ⟨Nat.le_refl i, hi⟩
            · rw [if_neg hbs] at h
              by_cases hlt : bytes i < 0x80
              · rw [if_pos hlt] at h
                have hrec := ih (i + 1) high (nchars + 1) maxchar
                  escFrom mc h
                exact ⟨by omega, hrec.2⟩
              · rw [if_neg hlt] at h
                cases hstep : utf8StepStrictDenote bytes i n with
                | none =>
                    rw [hstep] at h
                    cases h
                | some q =>
                    rcases q with ⟨cp, sl⟩
                    rw [hstep] at h
                    dsimp only at h
                    by_cases hnc : tinyIsNoncharacter cp = true
                    · rw [if_pos hnc] at h
                      cases h
                    · rw [if_neg hnc] at h
                      have hrec := ih (i + sl) true (nchars + 1)
                        (Nat.max maxchar cp) escFrom mc h
                      exact ⟨by omega, hrec.2⟩
      · rw [if_neg hi] at h
        cases h

private theorem tinyKey_kc_ids_le_owned_any {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks) (x : ObjId) :
    ks.kc.ids.occurs x ≤ ks.st.inv.owned.occurs x := by
  have h := hinv.combined x
  omega

private theorem tinyRetainCachedModel_err (s : Invocation) (o : ObjId) :
    (s.retainCachedModel o).err = s.err := by
  unfold Invocation.retainCachedModel
  cases h : s.heap.lookup o with
  | none => rfl
  | some e =>
      by_cases himm : e.immortal = true
      · simp [himm]
      · simp [himm, Invocation.acquire]

private theorem tinyKeyRetainStep_residual {S : Singletons} {m0 : Mem}
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    {obj : ObjId} (hobj : obj ∈ ks.kc.ids)
    (herr : ks.st.inv.err = none) :
    let ks' := tinyKeyRetainStep ks obj
    TinyKeyInvariant S m0 ks' ∧
      ks'.st.mem = ks.st.mem ∧ ks'.st.doc = ks.st.doc ∧
      ks'.st.cur = ks.st.cur ∧ ks'.st.items = ks.st.items ∧
      ks'.st.codes = ks.st.codes ∧
      ks'.st.inv.err = none ∧
      obj ∈ ks'.st.inv.owned ∧ obj ∉ ks'.st.inv.errRefs ∧
      (∀ x : ObjId, tinyResidualOwned ks' x =
        tinyResidualOwned ks x + (if x = obj then 1 else 0)) := by
  let ks' := tinyKeyRetainStep ks obj
  have hlive : ks.st.inv.heap.live obj = true := hinv.cache.live obj hobj
  have hret := tinyKeyRetainStep_contract (S := S) (m0 := m0)
    (ks := ks) hinv hobj
  rcases hret with ⟨hInv', -, -, -⟩
  have herrEq : ks'.st.inv.err = ks.st.inv.err := by
    change (ks.st.inv.retainCachedModel obj).err = ks.st.inv.err
    exact tinyRetainCachedModel_err ks.st.inv obj
  have herrNone : ks'.st.inv.err = none := herrEq.trans herr
  have hoccAll : ∀ x : ObjId, ks'.st.inv.owned.occurs x =
      ks.st.inv.owned.occurs x + (if x = obj then 1 else 0) := by
    intro x
    change (ks.st.inv.retainCachedModel obj).owned.occurs x =
      ks.st.inv.owned.occurs x + (if x = obj then 1 else 0)
    exact retainCachedModel_owned_occurs_all hlive x
  have hmemObj : obj ∈ ks'.st.inv.owned := by
    have hpos : 0 < ks'.st.inv.owned.occurs obj := by
      rw [hoccAll obj]
      simp
    exact mem_of_occurs_pos_local hpos
  have hres : ∀ x : ObjId, tinyResidualOwned ks' x =
      tinyResidualOwned ks x + (if x = obj then 1 else 0) := by
    intro x
    unfold tinyResidualOwned
    have hkceq : ks'.kc = ks.kc := rfl
    rw [hoccAll x, hkceq]
    by_cases hx : x = obj
    · subst x
      rw [if_pos rfl]
      have hle := tinyKey_kc_ids_le_owned_any hinv obj
      omega
    · rw [if_neg hx]
      simp
  refine ⟨hInv', rfl, rfl, rfl, rfl, rfl, herrNone, hmemObj, ?_, hres⟩
  intro hmem
  have hnil : ks'.st.inv.errRefs = [] := by
    simp [Invocation.errRefs, herrNone]
  rw [hnil] at hmem
  cases hmem

private theorem tinyStringKeyedAsciiStep_residual_contract
    {S : Singletons} {E : Env} {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops)
    {m0 : Mem} {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (herr : ks.st.inv.err = none)
    {bytes : List UInt8} {len : Nat} (hlen : len ≤ bytes.length)
    (isKey : Bool) :
    let out := tinyStringKeyedAsciiStep ops.newAscii isKey bytes len ks
    TinyKeyInvariant S m0 out.2 ∧
    out.2.st.mem = ks.st.mem ∧ out.2.st.doc = ks.st.doc ∧
    out.2.st.cur = ks.st.cur ∧ out.2.st.items = ks.st.items ∧
    out.2.st.codes = ks.st.codes ∧
    ((∀ o : ObjId, out.1 = .ok o →
        out.2.st.inv.err = none ∧
        o ∈ out.2.st.inv.owned ∧ o ∉ out.2.st.inv.errRefs ∧
        (∀ x : ObjId, tinyResidualOwned out.2 x =
          tinyResidualOwned ks x + (if x = o then 1 else 0))) ∧
    (∀ e : TinySourceError, out.1 = .error e →
        (∃ f : Fail, e = .fail f) ∧
        out.2.st.inv.errRefs = [] ∧
        (∀ x : ObjId, tinyResidualOwned out.2 x = tinyResidualOwned ks x))) := by
  unfold tinyStringKeyedAsciiStep
  dsimp only
  by_cases hg : (isKey && decide (len ≤ keyCacheMaxLen)) = true
  · rw [if_pos hg]
    have hlk := tinyKeyLookupStep_contract (S := S) (m0 := m0)
      (ks := ks) hinv hlen
    dsimp only at hlk
    cases hlookup : tinyKeyLookupStep ks bytes len with
    | mk hit lk2 =>
        simp only [hlookup] at hlk
        rcases hlk with ⟨hInvLk, -, hHit, hMiss⟩
        cases hit with
        | some key =>
            dsimp only
            obtain ⟨hkeyIds, hstLk, hidsLk, -, -⟩ := hHit key rfl
            have hkeyIdsLk : key ∈ lk2.kc.ids := by
              rw [hidsLk]
              exact hkeyIds
            have hherrLk : lk2.st.inv.err = none := by
              rw [hstLk]
              exact herr
            have hret := tinyKeyRetainStep_residual (S := S) (m0 := m0)
              (ks := lk2) (obj := key) hInvLk hkeyIdsLk hherrLk
            dsimp only at hret
            rcases hret with ⟨hInvRet, hmemRet, hdocRet, hcurRet, hitemsRet,
              hcodesRet, herrRet, hmemOwnRet, herrObjRet, hresRet⟩
            refine ⟨hInvRet, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simpa [hstLk] using hmemRet
            · simpa [hstLk] using hdocRet
            · simpa [hstLk] using hcurRet
            · simpa [hstLk] using hitemsRet
            · simpa [hstLk] using hcodesRet
            · intro o ho
              injection ho with hoEq
              have hoEq' : o = key := hoEq.symm
              subst o
              refine ⟨herrRet, hmemOwnRet, herrObjRet, ?_⟩
              intro x
              have hl2res : tinyResidualOwned lk2 x =
                  tinyResidualOwned ks x := by
                unfold tinyResidualOwned
                rw [hstLk, hidsLk]
              rw [hresRet x, hl2res]
            · intro e he
              cases he
        | none =>
            dsimp only
            have hl2st : lk2.st = ks.st := by
              rcases hMiss rfl with ⟨-, hEq⟩ | ⟨-, hst, -, -, -⟩
              · rw [hEq]
              · exact hst
            have hl2ids : lk2.kc.ids = ks.kc.ids := by
              rcases hMiss rfl with ⟨-, hEq⟩ | ⟨-, -, -, hids, -⟩
              · rw [hEq]
              · exact hids
            cases hna : ops.newAscii lk2 bytes len with
            | mk r ksA =>
                cases r with
                | error f =>
                    dsimp only
                    obtain ⟨-, hInvA, hmemA, hdocA, hcurA, hitemsA,
                      hcodesA, hkcA, hownA, herrRefsA⟩ :=
                      tinyNewAscii_err_facts (S := S) (E := E) (ops := ops)
                        hspec hInvLk hna
                    refine ⟨hInvA, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [hmemA, hl2st]
                    · rw [hdocA, hl2st]
                    · rw [hcurA, hl2st]
                    · rw [hitemsA, hl2st]
                    · rw [hcodesA, hl2st]
                    · intro o ho
                      cases ho
                    · intro e he
                      injection he with heEq
                      have heEq' : e = .fail f := heEq.symm
                      subst e
                      refine ⟨⟨f, rfl⟩, herrRefsA, ?_⟩
                      intro x
                      unfold tinyResidualOwned
                      rw [hownA, hl2st, hkcA, hl2ids]
                | ok obj =>
                    dsimp only
                    obtain ⟨hInvA, hmemA, hdocA, hcurA, hitemsA, hcodesA,
                      hkcA, herrA, hliveA, herrObjA, hoccA⟩ :=
                      tinyNewAscii_ok_facts (S := S) (E := E) (ops := ops)
                        hspec hInvLk hna
                    have hstoreInv := tinyKeyStore_invariant_nonempty
                      (S := S) (m0 := m0) (ks := ksA) (bytes := bytes)
                      (len := len) (obj := obj) hInvA hlen
                      (fun _ _ => hliveA) (fun _ _ => herrObjA)
                    rcases hstoreInv with ⟨hInvS, -, hmono⟩
                    have hstoreFrames := tinyKeyStore_contract (S := S)
                      (m0 := m0) (ks := ksA) (bytes := bytes) (len := len)
                      (obj := obj) hInvA hlen
                      (fun _ _ => hliveA) (fun _ _ => herrObjA)
                    dsimp only at hstoreFrames
                    rcases hstoreFrames with
                      ⟨-, -, -, -, -, herrS0, hmemS0, hdocS0, hcurS0,
                        hitemsS0, hcodesS0⟩
                    have hmemS : (tinyKeyStoreState ksA bytes len obj).st.mem =
                        ksA.st.mem := by
                      simpa [tinyKeyStoreState] using hmemS0
                    have hdocS : (tinyKeyStoreState ksA bytes len obj).st.doc =
                        ksA.st.doc := by
                      simpa [tinyKeyStoreState] using hdocS0
                    have hcurS : (tinyKeyStoreState ksA bytes len obj).st.cur =
                        ksA.st.cur := by
                      simpa [tinyKeyStoreState] using hcurS0
                    have hitemsS :
                        (tinyKeyStoreState ksA bytes len obj).st.items =
                          ksA.st.items := by
                      simpa [tinyKeyStoreState] using hitemsS0
                    have hcodesS :
                        (tinyKeyStoreState ksA bytes len obj).st.codes =
                          ksA.st.codes := by
                      simpa [tinyKeyStoreState] using hcodesS0
                    have herrS : (tinyKeyStoreState ksA bytes len obj).st.inv.err =
                        ksA.st.inv.err := by
                      simpa [tinyKeyStoreState] using herrS0
                    have hstoreRes := tinyCacheStore_invariant (S := S) (m0 := m0)
                      (st := tinyKeyClientToCache ksA)
                      (bytes := bytes) (len := len) (obj := obj)
                      ⟨hInvA.tiny, hInvA.cache, hInvA.combined⟩ hlen
                      (fun _ _ => hliveA) (fun _ _ => herrObjA)
                    rcases hstoreRes with ⟨-, -, -, -, -, -, -, hresStore⟩
                    have hresStore' : ∀ x : ObjId,
                        tinyResidualOwned (tinyKeyStoreState ksA bytes len obj) x =
                          tinyResidualOwned ksA x := by
                      intro x
                      simpa [tinyResidualOwned, tinyKeyStoreState,
                        tinyCacheStore, tinyKeyClientToCache] using hresStore x
                    have herrOut :
                        (tinyKeyStoreState ksA bytes len obj).st.inv.err = none := by
                      rw [herrS, herrA, hl2st, herr]
                    have hoccAPos : 0 < ksA.st.inv.owned.occurs obj := by
                      rw [hoccA obj]
                      have hif : (if obj = obj then (1 : Nat) else 0) = 1 := by
                        simp
                      rw [hif]
                      omega
                    have hoccSPos :
                        0 < (tinyKeyStoreState ksA bytes len obj).st.inv.owned.occurs obj := by
                      omega
                    have hmemOwnS : obj ∈
                        (tinyKeyStoreState ksA bytes len obj).st.inv.owned :=
                      mem_of_occurs_pos_local hoccSPos
                    have herrObjS : obj ∉
                        (tinyKeyStoreState ksA bytes len obj).st.inv.errRefs := by
                      simp [Invocation.errRefs, herrOut]
                    have hresA : ∀ x : ObjId, tinyResidualOwned ksA x =
                        tinyResidualOwned lk2 x +
                          (if x = obj then 1 else 0) := by
                      intro x
                      unfold tinyResidualOwned
                      rw [hoccA x, hkcA]
                      by_cases hx : x = obj
                      · subst x
                        rw [if_pos rfl]
                        have hle := tinyKey_kc_ids_le_owned_any hInvLk obj
                        omega
                      · rw [if_neg hx]
                        simp
                    have hresFinal : ∀ x : ObjId,
                        tinyResidualOwned (tinyKeyStoreState ksA bytes len obj) x =
                          tinyResidualOwned ks x +
                            (if x = obj then 1 else 0) := by
                      intro x
                      have hl2res : tinyResidualOwned lk2 x =
                          tinyResidualOwned ks x := by
                        unfold tinyResidualOwned
                        rw [hl2st, hl2ids]
                      rw [hresStore' x, hresA x, hl2res]
                    have hmemFinal :
                        (tinyKeyStoreState ksA bytes len obj).st.mem =
                          ks.st.mem := by
                      rw [hmemS, hmemA, hl2st]
                    have hdocFinal :
                        (tinyKeyStoreState ksA bytes len obj).st.doc =
                          ks.st.doc := by
                      rw [hdocS, hdocA, hl2st]
                    have hcurFinal :
                        (tinyKeyStoreState ksA bytes len obj).st.cur =
                          ks.st.cur := by
                      rw [hcurS, hcurA, hl2st]
                    have hitemsFinal :
                        (tinyKeyStoreState ksA bytes len obj).st.items =
                          ks.st.items := by
                      rw [hitemsS, hitemsA, hl2st]
                    have hcodesFinal :
                        (tinyKeyStoreState ksA bytes len obj).st.codes =
                          ks.st.codes := by
                      rw [hcodesS, hcodesA, hl2st]
                    refine ⟨hInvS, hmemFinal, hdocFinal, hcurFinal,
                      hitemsFinal, hcodesFinal, ?_, ?_⟩
                    · intro o ho
                      injection ho with hoEq
                      have hoEq' : o = obj := hoEq.symm
                      subst o
                      refine ⟨herrOut, hmemOwnS, herrObjS, ?_⟩
                      intro x
                      exact hresFinal x
                    · intro e he
                      cases he
  · rw [if_neg hg]
    cases hna : ops.newAscii ks bytes len with
    | mk r ksA =>
        cases r with
        | error f =>
            dsimp only
            obtain ⟨-, hInvA, hmemA, hdocA, hcurA, hitemsA, hcodesA,
              hkcA, hownA, herrRefsA⟩ :=
              tinyNewAscii_err_facts (S := S) (E := E) (ops := ops)
                hspec hinv hna
            refine ⟨hInvA, hmemA, hdocA, hcurA, hitemsA, hcodesA, ?_, ?_⟩
            · intro o ho
              cases ho
            · intro e he
              injection he with heEq
              have heEq' : e = .fail f := heEq.symm
              subst e
              refine ⟨⟨f, rfl⟩, herrRefsA, ?_⟩
              intro x
              unfold tinyResidualOwned
              rw [hownA, hkcA]
        | ok obj =>
            dsimp only
            obtain ⟨hInvA, hmemA, hdocA, hcurA, hitemsA, hcodesA, hkcA,
              herrA, hliveA, herrObjA, hoccA⟩ :=
              tinyNewAscii_ok_facts (S := S) (E := E) (ops := ops)
                hspec hinv hna
            have herrOut : ksA.st.inv.err = none := herrA.trans herr
            have hoccPos : 0 < ksA.st.inv.owned.occurs obj := by
              rw [hoccA obj]
              have hif : (if obj = obj then (1 : Nat) else 0) = 1 := by
                simp
              rw [hif]
              omega
            have hmemOwn : obj ∈ ksA.st.inv.owned :=
              mem_of_occurs_pos_local hoccPos
            have hresA : ∀ x : ObjId, tinyResidualOwned ksA x =
                tinyResidualOwned ks x + (if x = obj then 1 else 0) := by
              intro x
              unfold tinyResidualOwned
              rw [hoccA x, hkcA]
              by_cases hx : x = obj
              · subst x
                rw [if_pos rfl]
                have hle := tinyKey_kc_ids_le_owned_any hinv obj
                omega
              · rw [if_neg hx]
                simp
            refine ⟨hInvA, hmemA, hdocA, hcurA, hitemsA, hcodesA, ?_, ?_⟩
            · intro o ho
              injection ho with hoEq
              have hoEq' : o = obj := hoEq.symm
              subst o
              refine ⟨herrOut, hmemOwn, herrObjA, ?_⟩
              intro x
              exact hresA x
            · intro e he
              cases he

/-- Complete `Tiny.escapedString` source method contract. -/
private theorem tinyEscapedStringStep_contract_aux {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops) (m0 : Mem)
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = []) (herr : ks.st.inv.err = none)
    (hnbound : ks.st.cur.n ≤ tinyBoundBytes)
    {start escFrom maxchar0 : Nat} (hcur : ks.st.cur.i = start)
    (hstart : start < escFrom) (hfrom : escFrom < ks.st.cur.n) :
    let out := tinyEscapedStringStep S E ops start escFrom maxchar0 ks
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
      (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) := by
  unfold tinyEscapedStringStep tinyEscapedStringStepDef
  dsimp only
  cases hpref : tinyEscapedPrefix ks.st.cur.bytes ks.st.cur.n start escFrom with
  | none =>
      simp only [hpref]
      refine ⟨?_, ?_⟩
      · intro o ho
        cases ho
      · intro e he
        cases he
        exact tinyMethodErrPost_self hinv hitems herr (Or.inl rfl)
  | some pref =>
      simp only [hpref]
      cases hbody : tinyEscapedBodyAux ks.st.cur.bytes ks.st.cur.n
          (ks.st.cur.n - escFrom + 1) escFrom maxchar0 pref with
      | fallback =>
          simp only [hbody]
          refine ⟨?_, ?_⟩
          · intro o ho
            cases ho
          · intro e he
            cases he
            exact tinyMethodErrPost_self hinv hitems herr (Or.inl rfl)
      | close i codes maxchar =>
          simp only [hbody]
          have hbounds := tinyEscapedBodyAux_close_bounds
            ks.st.cur.bytes ks.st.cur.n (ks.st.cur.n - escFrom + 1)
            escFrom maxchar0 pref i codes maxchar hbody
          obtain ⟨hfrom_le, hi_lt⟩ := hbounds
          generalize hks0 : ({ ks with st := { ks.st with
              cur := { ks.st.cur with i := i + 1 } } }) = ks'
          have hks' : ks' = ({ ks with st := { ks.st with
              cur := { ks.st.cur with i := i + 1 } } }) := hks0.symm
          have hinv' : TinyKeyInvariant S m0 ks' := by
            have hi1 : i + 1 ≤ ks.st.cur.n := by omega
            refine ⟨?_, ?_, ?_⟩
            · simpa [hks'] using hinv.tiny.cursorPos (i' := i + 1) hi1
            · simpa [hks'] using hinv.cache
            · intro x
              simpa [hks'] using hinv.combined x
          cases hres : ops.newUnicodeFromCodes ks' codes codes.length maxchar with
          | mk r ks'' =>
              cases r with
              | ok o =>
                  dsimp only
                  refine ⟨?_, ?_⟩
                  · intro o' ho'
                    injection ho' with hoEq
                    have hoEq' : o' = o := hoEq.symm
                    subst o'
                    have hspecOk := hspec.newUnicodeFromCodes_ok
                      (m0 := m0) (ks := ks') (ks' := ks'')
                      (codes := codes) (nchars := codes.length)
                      (maxchar := maxchar) (k := o) hinv' hres
                    obtain ⟨hokFrame, rest1⟩ := hspecOk
                    obtain ⟨out, rest2⟩ := rest1
                    obtain ⟨st, hcontent, -, -⟩ := rest2
                    unfold TinyConstructorOkFrame at hokFrame
                    rcases hokFrame with ⟨hKF, hitemsOK, hownedRes⟩
                    unfold TinyKeyFrame at hKF
                    rcases hKF with ⟨hInv'', hmem'', hdoc'', hcur'',
                      hcodes'', hkc''⟩
                    unfold TinyOwnedResult at hownedRes
                    rcases hownedRes with ⟨hms'', hoccO, hoccOther⟩
                    have herrEq := tinyUnicodeNewContent_err hcontent
                    have herrPre : ks'.st.inv.err = none := by
                      simpa [hks'] using herr
                    have herrNone : ks''.st.inv.err = none := by
                      exact herrEq.trans herrPre
                    have herrObj : o ∉ ks''.st.inv.errRefs :=
                      tinyUnicodeNewContent_fresh_not_errRefs
                        hinv'.tiny.multiSafe hcontent
                    have hoccPos : 0 < ks''.st.inv.owned.occurs o := by
                      rw [hoccO]
                      omega
                    have hmemOwn : o ∈ ks''.st.inv.owned :=
                      mem_of_occurs_pos_local hoccPos
                    have hitems'' : ks''.st.items = [] := by
                      rw [hitemsOK]
                      simpa [hks'] using hitems
                    have hkcEq : ks''.kc = ks.kc := by
                      simpa [hks'] using hkc''
                    have hownOcc : ∀ x : ObjId,
                        ks''.st.inv.owned.occurs x =
                          ks.st.inv.owned.occurs x +
                            (if x = o then 1 else 0) := by
                      intro x
                      by_cases hx : x = o
                      · subst x
                        rw [hoccO]
                        have hpreOcc : ks'.st.inv.owned.occurs o =
                            ks.st.inv.owned.occurs o := by simp [hks']
                        rw [hpreOcc]
                        simp
                      · rw [hoccOther x hx]
                        have hpreOcc : ks'.st.inv.owned.occurs x =
                            ks.st.inv.owned.occurs x := by simp [hks']
                        rw [hpreOcc]
                        simp [hx]
                    have hcurEq : ks''.st.cur = ks'.st.cur := hcur''
                    have hinew : ks''.st.cur.i = i + 1 := by
                      simpa [hcurEq, hks']
                    have hnewn : ks''.st.cur.n = ks.st.cur.n := by
                      simpa [hcurEq, hks']
                    have hbytesCur : ks''.st.cur.bytes = ks.st.cur.bytes := by
                      simpa [hcurEq, hks']
                    unfold TinyMethodOkPost
                    refine ⟨hInv'', ?_, ?_, hnewn, hbytesCur, hitems'',
                      ?_, herrNone, hmemOwn, herrObj, ?_, ?_, ?_⟩
                    · simpa [hks'] using hmem''
                    · simpa [hks'] using hdoc''
                    · simpa [hks'] using hcodes''
                    · omega
                    · omega
                    · intro x
                      unfold tinyResidualOwned
                      rw [hownOcc x]
                      have hkcIds : ks''.kc.ids.occurs x =
                          ks.kc.ids.occurs x := by
                        rw [hkcEq]
                      rw [hkcIds]
                      by_cases hx : x = o
                      · subst x
                        rw [if_pos rfl]
                        have hle := tinyKey_kc_ids_le_owned hinv hitems o
                        omega
                      · rw [if_neg hx]
                        simp
                  · intro e he
                    cases he
              | error f =>
                  dsimp only
                  refine ⟨?_, ?_⟩
                  · intro o' ho'
                    cases ho'
                  · intro e he
                    injection he with heEq
                    have heEq' : e = .fail f := heEq.symm
                    subst e
                    have hspecErr := hspec.newUnicodeFromCodes_err
                      (m0 := m0) (ks := ks') (ks' := ks'')
                      (codes := codes) (nchars := codes.length)
                      (maxchar := maxchar) (f := f) hinv' hres
                    obtain ⟨-, hframe, rest1⟩ := hspecErr
                    obtain ⟨out, rest2⟩ := rest1
                    obtain ⟨e0, hpostErr⟩ := rest2
                    have hpost := tinyUnicodeNewErr_post (E := E)
                      (a := (codes.length : Int))
                      (b := (unicodeCallMaxchar maxchar : Int)) hpostErr
                    unfold TinyConstructorErrFrame at hframe
                    rcases hframe with ⟨hKF, hitemsEq⟩
                    unfold TinyKeyFrame at hKF
                    rcases hKF with ⟨hInv'', hmem'', hdoc'', hcur'',
                      hcodes'', hkc''⟩
                    have hitems'' : ks''.st.items = [] := by
                      rw [hitemsEq]
                      simpa [hks'] using hitems
                    have hkcEq : ks''.kc = ks.kc := by
                      simpa [hks'] using hkc''
                    have hownEq : ks''.st.inv.owned = ks.st.inv.owned := by
                      have hpreOcc : ks'.st.inv.owned = ks.st.inv.owned := by
                        simp [hks']
                      exact hpost.1.trans hpreOcc
                    have hcurEq : ks''.st.cur = ks'.st.cur := hcur''
                    have hnewn : ks''.st.cur.n = ks.st.cur.n := by
                      simpa [hcurEq, hks']
                    have hbytesCur : ks''.st.cur.bytes = ks.st.cur.bytes := by
                      simpa [hcurEq, hks']
                    unfold TinyMethodErrPost
                    refine ⟨hInv'', ?_, ?_, hnewn, hbytesCur, hitems'',
                      ?_, ?_, ?_, Or.inr ⟨f, rfl⟩⟩
                    · simpa [hks'] using hmem''
                    · simpa [hks'] using hdoc''
                    · simpa [hks'] using hcodes''
                    · intro x
                      unfold tinyResidualOwned
                      rw [hownEq, hkcEq]
                    · exact hpost.2

/-! ## Source method contracts -/

/-- Complete `Tiny.string` source method contract. -/
theorem tinyStringStep_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops) (isKey : Bool) (m0 : Mem) :
    TinyFullMethodSpec S m0 (tinyStringStep S E ops isKey) := by
  unfold TinyFullMethodSpec
  intro ks hinv hitems herr hi hn
  unfold tinyStringStep tinyStringStepDef
  dsimp only
  cases hscan : tinyStringScanAux ks.st.cur.bytes ks.st.cur.n
      (ks.st.cur.n - (ks.st.cur.i + 1) + 1) (ks.st.cur.i + 1)
      false 0 0 with
  | fallback =>
      simp only [hscan]
      refine ⟨?_, ?_⟩
      · intro o ho
        cases ho
      · intro e he
        cases he
        exact tinyMethodErrPost_self hinv hitems herr (Or.inl rfl)
  | escape escFrom maxchar =>
      simp only [hscan]
      have hbounds := tinyStringScanAux_escape_bounds ks.st.cur.bytes
        ks.st.cur.n (ks.st.cur.n - (ks.st.cur.i + 1) + 1)
        (ks.st.cur.i + 1) false 0 0 escFrom maxchar hscan
      obtain ⟨hfrom_ge, hfrom_lt⟩ := hbounds
      have hstart : ks.st.cur.i < escFrom := by omega
      have hout := tinyEscapedStringStep_contract_aux (S := S) (E := E)
        (ops := ops) (hspec := hspec) (m0 := m0) (ks := ks)
        (hinv := hinv) (hitems := hitems) (herr := herr) (hnbound := hn)
        (start := ks.st.cur.i) (escFrom := escFrom) (maxchar0 := maxchar)
        (hcur := rfl) (hstart := hstart) (hfrom := hfrom_lt)
      simpa [tinyEscapedStringStep] using hout
  | close i high nchars maxchar =>
      simp only [hscan]
      have hbounds := tinyStringScanAux_close_bounds ks.st.cur.bytes
        ks.st.cur.n (ks.st.cur.n - (ks.st.cur.i + 1) + 1)
        (ks.st.cur.i + 1) false 0 0 i high nchars maxchar hscan
      obtain ⟨hi_ge, hi_lt⟩ := hbounds
      generalize hbody0 : (tinyStringBytesFrom ks.st.cur.bytes
        (ks.st.cur.i + 1) (i - (ks.st.cur.i + 1))) = body
      have hbody : body = tinyStringBytesFrom ks.st.cur.bytes
        (ks.st.cur.i + 1) (i - (ks.st.cur.i + 1)) := hbody0.symm
      generalize hblen0 : (i - (ks.st.cur.i + 1)) = blen
      have hblen : blen = i - (ks.st.cur.i + 1) := hblen0.symm
      generalize hks0 : ({ ks with st := { ks.st with
          cur := { ks.st.cur with i := i + 1 } } }) = ks'
      have hks' : ks' = ({ ks with st := { ks.st with
          cur := { ks.st.cur with i := i + 1 } } }) := hks0.symm
      have hinv' : TinyKeyInvariant S m0 ks' := by
        have hi1 : i + 1 ≤ ks.st.cur.n := by omega
        refine ⟨?_, ?_, ?_⟩
        · simpa [hks'] using hinv.tiny.cursorPos (i' := i + 1) hi1
        · simpa [hks'] using hinv.cache
        · intro x
          simpa [hks'] using hinv.combined x
      have hitems' : ks'.st.items = [] := by
        simpa [hks'] using hitems
      have hlen : blen ≤ body.length := by
        simp [hbody, hblen, tinyStringBytesFrom_length]
      have herrK : ks'.st.inv.err = none := by
        simpa [hks'] using herr
      by_cases hlow : (!high) = true
      · rw [if_pos hlow]
        have hkeyed := tinyStringKeyedAsciiStep_residual_contract
          (S := S) (E := E) (ops := ops) (hspec := hspec)
          (m0 := m0) (ks := ks') (hinv := hinv') (herr := herrK)
          (bytes := body) (len := blen) (hlen := hlen) (isKey := isKey)
        dsimp only at hkeyed
        rcases hkeyed with ⟨hInvOut, hmemOut, hdocOut, hcurOut, hitemsOut,
          hcodesOut, hOk, hErr⟩
        refine ⟨?_, ?_⟩
        · intro o ho
          obtain ⟨herrOut, hmemOwn, herrObj, hresOut⟩ := hOk o ho
          have hnewn : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.cur.n = ks.st.cur.n := by
            rw [hcurOut]
            simp [hks']
          have hbytesCur : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.cur.bytes = ks.st.cur.bytes := by
            rw [hcurOut]
            simp [hks']
          have hinew : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.cur.i = i + 1 := by
            rw [hcurOut]
            simp [hks']
          have hitemsOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.items = [] := by
            rw [hitemsOut]
            simpa [hks'] using hitems
          have hcodesOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.codes = ks.st.codes := by
            rw [hcodesOut]
            simp [hks']
          have hresPre : ∀ x : ObjId, tinyResidualOwned ks' x =
              tinyResidualOwned ks x := by
            intro x
            simp [tinyResidualOwned, hks']
          have hmemOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.mem = ks.st.mem := by
            rw [hmemOut]
            simp [hks']
          have hdocOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.doc = ks.st.doc := by
            rw [hdocOut]
            simp [hks']
          unfold TinyMethodOkPost
          refine ⟨hInvOut, hmemOut', hdocOut', hnewn, hbytesCur,
            hitemsOut', hcodesOut', herrOut, hmemOwn, herrObj, ?_, ?_, ?_⟩
          · omega
          · omega
          · intro x
            rw [hresOut x, hresPre x]
        · intro e he
          obtain ⟨⟨f, hef⟩, herrRefsOut, hresOut⟩ := hErr e he
          have hnewn : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.cur.n = ks.st.cur.n := by
            rw [hcurOut]
            simp [hks']
          have hbytesCur : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.cur.bytes = ks.st.cur.bytes := by
            rw [hcurOut]
            simp [hks']
          have hitemsOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.items = [] := by
            rw [hitemsOut]
            simpa [hks'] using hitems
          have hcodesOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.codes = ks.st.codes := by
            rw [hcodesOut]
            simp [hks']
          have hmemOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.mem = ks.st.mem := by
            rw [hmemOut]
            simp [hks']
          have hdocOut' : (tinyStringKeyedAsciiStep ops.newAscii isKey body
              blen ks').2.st.doc = ks.st.doc := by
            rw [hdocOut]
            simp [hks']
          have hresPre : ∀ x : ObjId, tinyResidualOwned ks' x =
              tinyResidualOwned ks x := by
            intro x
            simp [tinyResidualOwned, hks']
          unfold TinyMethodErrPost
          refine ⟨hInvOut, hmemOut', hdocOut', hnewn, hbytesCur,
            hitemsOut', hcodesOut', ?_, ?_, Or.inr ⟨f, hef⟩⟩
          · intro x
            rw [hresOut x, hresPre x]
          · exact herrRefsOut
      · rw [if_neg hlow]
        cases hres : ops.newUnicodeKnown ks' body blen nchars maxchar with
        | mk r ks'' =>
            cases r with
            | ok o =>
                dsimp only
                refine ⟨?_, ?_⟩
                · intro o' ho'
                  injection ho' with hoEq
                  have hoEq' : o' = o := hoEq.symm
                  subst o'
                  obtain ⟨hInv'', hmem'', hdoc'', hcur'', hitemsK, hcodesK,
                    hkc'', herrA, -, herrObjA, hoccAll⟩ :=
                    tinyNewUnicodeKnown_ok_facts (S := S) (E := E)
                      (ops := ops) (hspec := hspec) (m0 := m0) (ks := ks')
                      (ks' := ks'') (bytes := body) (len := blen)
                      (nchars := nchars) (maxchar := maxchar) (k := o)
                      hinv' hres
                  have herrPre : ks'.st.inv.err = none := by
                    simpa [hks'] using herr
                  have herrOut : ks''.st.inv.err = none :=
                    herrA.trans herrPre
                  have hoccPos : 0 < ks''.st.inv.owned.occurs o := by
                    rw [hoccAll o]
                    have hif : (if o = o then (1 : Nat) else 0) = 1 := by
                      simp
                    rw [hif]
                    omega
                  have hmemOwn : o ∈ ks''.st.inv.owned :=
                    mem_of_occurs_pos_local hoccPos
                  have hresKnown : ∀ x : ObjId, tinyResidualOwned ks'' x =
                      tinyResidualOwned ks' x +
                        (if x = o then 1 else 0) := by
                    intro x
                    unfold tinyResidualOwned
                    rw [hoccAll x, hkc'']
                    by_cases hx : x = o
                    · subst x
                      rw [if_pos rfl]
                      have hle := tinyKey_kc_ids_le_owned_any hinv' o
                      omega
                    · rw [if_neg hx]
                      simp
                  have hresPre : ∀ x : ObjId, tinyResidualOwned ks' x =
                      tinyResidualOwned ks x := by
                    intro x
                    simp [tinyResidualOwned, hks']
                  have hnewn : ks''.st.cur.n = ks.st.cur.n := by
                    simpa [hcur'', hks']
                  have hbytesCur : ks''.st.cur.bytes = ks.st.cur.bytes := by
                    simpa [hcur'', hks']
                  have hinew : ks''.st.cur.i = i + 1 := by
                    simpa [hcur'', hks']
                  have hitems'' : ks''.st.items = [] := by
                    rw [hitemsK]
                    simpa [hks'] using hitems
                  have hcodes'' : ks''.st.codes = ks.st.codes := by
                    simpa [hcodesK, hks']
                  unfold TinyMethodOkPost
                  refine ⟨hInv'', ?_, ?_, hnewn, hbytesCur, hitems'',
                    hcodes'', herrOut, hmemOwn, herrObjA, ?_, ?_, ?_⟩
                  · simpa [hks'] using hmem''
                  · simpa [hks'] using hdoc''
                  · omega
                  · omega
                  · intro x
                    rw [hresKnown x, hresPre x]
                · intro e he
                  cases he
            | error f =>
                dsimp only
                refine ⟨?_, ?_⟩
                · intro o' ho'
                  cases ho'
                · intro e he
                  injection he with heEq
                  have heEq' : e = .fail f := heEq.symm
                  subst e
                  obtain ⟨-, hInv'', hmem'', hdoc'', hcur'', hitemsK, hcodesK,
                    hkc'', hownEq, herrRefs''⟩ :=
                    tinyNewUnicodeKnown_err_facts (S := S) (E := E)
                      (ops := ops) (hspec := hspec) (m0 := m0) (ks := ks')
                      (ks' := ks'') (bytes := body) (len := blen)
                      (nchars := nchars) (maxchar := maxchar) (f := f)
                      hinv' hres
                  have hnewn : ks''.st.cur.n = ks.st.cur.n := by
                    simpa [hcur'', hks']
                  have hbytesCur : ks''.st.cur.bytes = ks.st.cur.bytes := by
                    simpa [hcur'', hks']
                  have hitems'' : ks''.st.items = [] := by
                    rw [hitemsK]
                    simpa [hks'] using hitems
                  have hcodes'' : ks''.st.codes = ks.st.codes := by
                    simpa [hcodesK, hks']
                  have hresPre : ∀ x : ObjId, tinyResidualOwned ks' x =
                      tinyResidualOwned ks x := by
                    intro x
                    simp [tinyResidualOwned, hks']
                  unfold TinyMethodErrPost
                  refine ⟨hInv'', ?_, ?_, hnewn, hbytesCur, hitems'',
                    hcodes'', ?_, herrRefs'', Or.inr ⟨f, rfl⟩⟩
                  · simpa [hks'] using hmem''
                  · simpa [hks'] using hdoc''
                  · intro x
                    have hresK : tinyResidualOwned ks'' x =
                        tinyResidualOwned ks' x := by
                      unfold tinyResidualOwned
                      rw [hownEq, hkc'']
                    rw [hresK, hresPre x]

/-- Complete `Tiny.escapedString` source method contract. -/
theorem tinyEscapedStringStep_contract {S : Singletons} {E : Env}
    {ops : TinyConstructorOps S E}
    (hspec : TinyConstructorOps.Spec S E ops) (m0 : Mem)
    {ks : TinyKeyClientState} (hinv : TinyKeyInvariant S m0 ks)
    (hitems : ks.st.items = []) (herr : ks.st.inv.err = none)
    (hnbound : ks.st.cur.n ≤ tinyBoundBytes)
    {start escFrom maxchar0 : Nat} (hcur : ks.st.cur.i = start)
    (hstart : start < escFrom) (hfrom : escFrom < ks.st.cur.n)
    (hquote : ks.st.cur.bytes start = 0x22)
    (hmax : maxchar0 ≤ 0x10FFFF) :
    let out := tinyEscapedStringStep S E ops start escFrom maxchar0 ks
    (∀ o, out.1 = .ok o → TinyMethodOkPost S m0 ks o out.2) ∧
      (∀ e, out.1 = .error e → TinyMethodErrPost S m0 ks e out.2) :=
  tinyEscapedStringStep_contract_aux (S := S) (E := E) (ops := ops)
    hspec m0 hinv hitems herr hnbound hcur hstart hfrom

#print axioms tinyStringStep_contract
#print axioms tinyEscapedStringStep_contract

end Zjson.MemoryBridge
