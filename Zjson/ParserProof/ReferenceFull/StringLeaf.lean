/-
# O7: the string leaf

`ModelFull.stringCoreFull` at an opening quote is the reference's `parseKey`/
`parseString`: on a body the model rejects the reference scan is an error, on a
valid body the reference stops one past the closing quote and the model pushes
`TAG_STRING p (close + 1)`, and on `close ≥ n` both reject.  The body relation
is the explicit `BodyOracle` hypothesis; the guard for the opening quote is the
stage-1 quote-open carry (`alignCarry ... .inside = false`).

The module carries the two `parseValue` unfoldings for the string arm
(`parseValue_quote_eq`, `parseString_eq`), the two O7 theorems, and kernel
`decide` witnesses for the ok, bad-body, and unterminated cases.  The
`[0x22, 0x80, 0x22]` boundary — `BodyOracle` is not implied by `CoveredPre` — is
`BodyBridge.bodyOracle_not_implied`, imported here and not restated.
-/
import Zjson.ParserProof.ReferenceFull.SimRef
import Zjson.ParserProof.ReferenceFull.BodyBridge
import Zjson.ParserProof.ReferenceFull.DiagLemmas

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.JsonSurface.Writer (packedWord)

/-! ## The string arm of the value parser -/

theorem parseValue_quote_eq {bs : Bytes} {i depth : Nat} (hb : bs[i]? = some 0x22) :
    parseValue bs i depth = parseString bs i := by
  rw [parseValue.eq_1]
  split
  · rename_i h; rw [hb] at h; cases h
  · rename_i h; rw [hb] at h; injection h with hh; exact absurd hh (by decide)
  · rename_i h; rw [hb] at h; injection h with hh; exact absurd hh (by decide)
  · rfl
  · rename_i h; rw [hb] at h; injection h with hh; exact absurd hh (by decide)
  · rename_i h; rw [hb] at h; injection h with hh; exact absurd hh (by decide)
  · rename_i h; rw [hb] at h; injection h with hh; exact absurd hh (by decide)
  · simp_all (config := { decide := true })

theorem parseString_eq {bs : Bytes} {i : Nat} :
    parseString bs i =
      match parseKey bs i with
      | .fail e => .fail e
      | .done k =>
          .done { tokens := [k.token], value := .string k.name, next := k.next,
                  consumed := k.consumed } := by
  unfold parseString
  cases parseKey bs i with
  | fail e => rfl
  | done k => rfl

/-! ## O7 -/

theorem stringCore_parseKey_agrees
    {i : EntryInput} {s : PhaseState} {kq kexit : Nat}
    (hinv : SimInv i s) (hbody : BodyOracle i s)
    (hkq : kq < i.base.ep.length)
    (hp : ModelFull.epAt i.base kq < i.base.n)
    (hquote : s.doc.getD (ModelFull.epAt i.base kq) 0 = 0x22)
    (hout : (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base kq)).inside = false)
    (hroom : s.count < s.capacity) :
    let p := ModelFull.epAt i.base kq
    let close := ModelFull.epAt i.base (kq + 1)
    match ModelFull.stringCoreFull i.base p close kexit s with
    | ⟨s', ks, .ok⟩ =>
        ∃ kref : LeanLLVM.JSON.Key p,
          LeanLLVM.JSON.parseKey (refBytes i s) p = .done kref ∧
          kref.token = Token.string ⟨p, close + 1⟩ ∧
          kref.next = close + 1 ∧
          ks = kexit ∧
          ModelFull.Step s s' ∧
          s'.tape = s.tape ++ [packedWord TAG_STRING p (close + 1)] ∧
          s'.count = s.count + 1
    | ⟨s', _, .invalid⟩ =>
        ∃ e, LeanLLVM.JSON.parseKey (refBytes i s) p = .fail (.invalid e) ∧
          DiagOK i s s'.error (.invalid e)
    | ⟨_, _, .limit⟩ => False
    | ⟨_, _, .aborted⟩ => False := by
  dsimp only
  have hlook : (refBytes i s)[(ModelFull.epAt i.base kq)]? = some 0x22 := by
    have h := (refBytes_getElem? (i := i) (s := s) hinv (j := (ModelFull.epAt i.base kq)) (c := 0x22) hp
      (by decide : 0x22 < 256)).mpr hquote
    exact h
  have hbv := hbody kq hkq hout hquote
  by_cases hc : (ModelFull.epAt i.base (kq + 1)) < i.base.n
  · unfold BodyVerdictAt at hbv
    rw [if_pos hc] at hbv
    split at hbv
    · rename_i cs stop hscan
      obtain ⟨hbvnone, hstop⟩ := hbv
      have hscan' : scanCharsEnd (refBytes i s) ((ModelFull.epAt i.base kq) + 1) 0 = .ok (cs, stop) := by
        simpa [refBytes] using hscan
      have hpstop : (ModelFull.epAt i.base kq) < stop.val := by
        obtain ⟨rest, hrest, hdrop⟩ := scanCharsEnd_sound hscan'
        have hok : scanChars ((refBytes i s).drop ((ModelFull.epAt i.base kq) + 1)) = .ok (cs, rest) := by
          rw [scanChars_eq]; exact hrest
        have hstr := (scanChars_iff _ _ _).mp hok
        have hlt := strChars_suffix_lt hstr
        rw [ByteString.length_drop] at hlt
        have hlen : ((refBytes i s).drop stop.val).length =
            (refBytes i s).length - stop.val :=
          ByteString.length_drop (refBytes i s) stop.val
        rw [hdrop] at hlen
        have hi : (ModelFull.epAt i.base kq) < (refBytes i s).length := length_gt_of_get? hlook
        have hle : stop.val ≤ (refBytes i s).length := by simpa [refBytes] using stop.2
        omega
      let kref : LeanLLVM.JSON.Key (ModelFull.epAt i.base kq) :=
        { token := Token.string ⟨(ModelFull.epAt i.base kq), stop.val⟩, name := cs, next := stop.val,
          consumed := hpstop }
      have hkey : LeanLLVM.JSON.parseKey (refBytes i s) (ModelFull.epAt i.base kq) = .done kref := by
        unfold LeanLLVM.JSON.parseKey
        split
        · split
          · rename_i e' hse
            rw [hscan'] at hse
            cases hse
          · rename_i cs' stop' hse
            have hpair : cs' = cs ∧ stop' = stop := by
              have h := hse.symm.trans hscan'
              injection h with h1
              injection h1 with h2 h3
              exact ⟨h2, h3⟩
            obtain ⟨hcs, hst⟩ := hpair
            dsimp only [kref]
            cases hst
            cases hcs
            rfl
        · simp_all (config := { decide := true })
      have hpush : (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).2 = true :=
        (pushWord_spec s _).1.mpr hroom
      have hsc : ModelFull.stringCoreFull i.base (ModelFull.epAt i.base kq) (ModelFull.epAt i.base (kq + 1)) kexit s =
          okOut (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1 kexit := by
        simp [ModelFull.stringCoreFull, hc, hbvnone, hpush]
      rw [hsc]
      dsimp only [okOut]
      have hstep : ModelFull.Step s (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1 :=
        pushWord_step_true (Prod.ext rfl hpush)
      have hstate := (pushWord_spec s _).2.1 hpush
      have htape : (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1.tape =
          s.tape ++ [packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1)] := by
        rw [hstate]
      have hcount : (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1.count =
          s.count + 1 := by
        rw [hstate]
      refine ⟨kref, hkey, ?_, ?_, rfl, hstep, htape, hcount⟩
      · dsimp only [kref]; rw [hstop]
      · dsimp only [kref]; rw [hstop]
    · rename_i e hscan
      obtain ⟨reason, off, hbvsom⟩ := hbv
      have hscan' : scanCharsEnd (refBytes i s) ((ModelFull.epAt i.base kq) + 1) 0 = .error e := by
        simpa [refBytes] using hscan
      have hsc : ModelFull.stringCoreFull i.base (ModelFull.epAt i.base kq) (ModelFull.epAt i.base (kq + 1)) kexit s =
          invOut s kexit reason off := by
        simp [ModelFull.stringCoreFull, hc, hbvsom]
      rw [hsc]
      dsimp only [invOut]
      refine ⟨rejectOf (ModelFull.epAt i.base kq) e, ?_, ?_⟩
      · unfold LeanLLVM.JSON.parseKey
        split
        · split
          · rename_i e' hse
            rw [hscan'] at hse
            injection hse with he
            rw [he] <;> rfl
          · rename_i cs' stop' hse
            rw [hscan'] at hse
            cases hse
        · simp_all (config := { decide := true })
      · intro hbse hexact
        obtain ⟨hspan, hwf⟩ := hbse kq hkq hp hout hquote
        exact body_pin_of_spanOk hspan hwf hbvsom hscan' hexact
  · unfold BodyVerdictAt at hbv
    rw [if_neg hc] at hbv
    obtain ⟨e, hscan⟩ := hbv
    have hscan' : scanCharsEnd (refBytes i s) ((ModelFull.epAt i.base kq) + 1) 0 = .error e := by
      simpa [refBytes] using hscan
    have hsc : ModelFull.stringCoreFull i.base (ModelFull.epAt i.base kq) (ModelFull.epAt i.base (kq + 1)) kexit s =
        invOut s kexit .unexpectedEnd (ModelFull.epAt i.base kq) := by
      simp [ModelFull.stringCoreFull, hc]
    rw [hsc]
    dsimp only [invOut]
    refine ⟨rejectOf (ModelFull.epAt i.base kq) e, ?_, ?_⟩
    · unfold LeanLLVM.JSON.parseKey
      split
      · split
        · rename_i e' hse
          rw [hscan'] at hse
          injection hse with he
          rw [he] <;> rfl
        · rename_i cs' stop' hse
          rw [hscan'] at hse
          cases hse
      · simp_all (config := { decide := true })
    · intro hbse _
      obtain ⟨hspan, -⟩ := hbse kq hkq hp hout hquote
      exact absurd hspan.2.2.1 hc

/-- The `parseString`/`parseValue` form the value relation consumes. -/
theorem stringCore_parseValue_agrees
    {i : EntryInput} {s : PhaseState} {kq kexit ir : Nat}
    (hinv : SimInv i s) (hbody : BodyOracle i s)
    (hkq : kq < i.base.ep.length)
    (hp : ModelFull.epAt i.base kq < i.base.n)
    (hquote : s.doc.getD (ModelFull.epAt i.base kq) 0 = 0x22)
    (hout : (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base kq)).inside = false)
    (hroom : s.count < s.capacity) :
    let p := ModelFull.epAt i.base kq
    let close := ModelFull.epAt i.base (kq + 1)
    match ModelFull.stringCoreFull i.base p close kexit s with
    | ⟨s', ks, .ok⟩ =>
        ∃ pv : LeanLLVM.JSON.Parsed p,
          LeanLLVM.JSON.parseValue (refBytes i s) p ir = .done pv ∧
          pv.tokens = [Token.string ⟨p, close + 1⟩] ∧
          pv.next = close + 1 ∧
          ks = kexit ∧
          ModelFull.Step s s' ∧
          s'.tape = s.tape ++ packedTokens pv.tokens ∧
          s'.count = s.count + pv.tokens.length
    | ⟨s', _, .invalid⟩ =>
        ∃ e, LeanLLVM.JSON.parseValue (refBytes i s) p ir = .fail (.invalid e) ∧
          DiagOK i s s'.error (.invalid e)
    | ⟨_, _, .limit⟩ => False
    | ⟨_, _, .aborted⟩ => False := by
  dsimp only
  have hlook : (refBytes i s)[(ModelFull.epAt i.base kq)]? = some 0x22 :=
    (refBytes_getElem? (i := i) (s := s) hinv (j := (ModelFull.epAt i.base kq)) (c := 0x22) hp
      (by decide : 0x22 < 256)).mpr hquote
  have hbv := hbody kq hkq hout hquote
  by_cases hc : (ModelFull.epAt i.base (kq + 1)) < i.base.n
  · unfold BodyVerdictAt at hbv
    rw [if_pos hc] at hbv
    split at hbv
    · rename_i cs stop hscan
      obtain ⟨hbvnone, hstop⟩ := hbv
      have hscan' : scanCharsEnd (refBytes i s) ((ModelFull.epAt i.base kq) + 1) 0 = .ok (cs, stop) := by
        simpa [refBytes] using hscan
      have hpstop : (ModelFull.epAt i.base kq) < stop.val := by
        obtain ⟨rest, hrest, hdrop⟩ := scanCharsEnd_sound hscan'
        have hok : scanChars ((refBytes i s).drop ((ModelFull.epAt i.base kq) + 1)) = .ok (cs, rest) := by
          rw [scanChars_eq]; exact hrest
        have hstr := (scanChars_iff _ _ _).mp hok
        have hlt := strChars_suffix_lt hstr
        rw [ByteString.length_drop] at hlt
        have hlen : ((refBytes i s).drop stop.val).length =
            (refBytes i s).length - stop.val :=
          ByteString.length_drop (refBytes i s) stop.val
        rw [hdrop] at hlen
        have hi : (ModelFull.epAt i.base kq) < (refBytes i s).length := length_gt_of_get? hlook
        have hle : stop.val ≤ (refBytes i s).length := by simpa [refBytes] using stop.2
        omega
      let kref : LeanLLVM.JSON.Key (ModelFull.epAt i.base kq) :=
        { token := Token.string ⟨(ModelFull.epAt i.base kq), stop.val⟩, name := cs, next := stop.val,
          consumed := hpstop }
      have hkey : LeanLLVM.JSON.parseKey (refBytes i s) (ModelFull.epAt i.base kq) = .done kref := by
        unfold LeanLLVM.JSON.parseKey
        split
        · split
          · rename_i e' hse
            rw [hscan'] at hse
            cases hse
          · rename_i cs' stop' hse
            have hpair : cs' = cs ∧ stop' = stop := by
              have h := hse.symm.trans hscan'
              injection h with h1
              injection h1 with h2 h3
              exact ⟨h2, h3⟩
            obtain ⟨hcs, hst⟩ := hpair
            dsimp only [kref]
            cases hst
            cases hcs
            rfl
        · simp_all (config := { decide := true })
      let pv : LeanLLVM.JSON.Parsed (ModelFull.epAt i.base kq) :=
        { tokens := [Token.string ⟨(ModelFull.epAt i.base kq), stop.val⟩], value := .string cs,
          next := stop.val, consumed := hpstop }
      have hpv : LeanLLVM.JSON.parseValue (refBytes i s) (ModelFull.epAt i.base kq) ir = .done pv := by
        rw [parseValue_quote_eq hlook, parseString_eq, hkey]
      have hpush : (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).2 = true :=
        (pushWord_spec s _).1.mpr hroom
      have hsc : ModelFull.stringCoreFull i.base (ModelFull.epAt i.base kq) (ModelFull.epAt i.base (kq + 1)) kexit s =
          okOut (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1 kexit := by
        simp [ModelFull.stringCoreFull, hc, hbvnone, hpush]
      rw [hsc]
      dsimp only [okOut]
      have hstep : ModelFull.Step s (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1 :=
        pushWord_step_true (Prod.ext rfl hpush)
      have hstate := (pushWord_spec s _).2.1 hpush
      have htape : (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1.tape =
          s.tape ++ packedTokens pv.tokens := by
        rw [hstate]
        simp [pv, packedTokens, packedToken, hstop]
      have hcount : (pushWord s (packedWord TAG_STRING (ModelFull.epAt i.base kq) ((ModelFull.epAt i.base (kq + 1)) + 1))).1.count =
          s.count + pv.tokens.length := by
        rw [hstate]
        simp [pv]
      refine ⟨pv, hpv, ?_, ?_, rfl, hstep, htape, hcount⟩
      · dsimp only [pv]; rw [hstop]
      · dsimp only [pv]; rw [hstop]
    · rename_i e hscan
      obtain ⟨reason, off, hbvsom⟩ := hbv
      have hscan' : scanCharsEnd (refBytes i s) ((ModelFull.epAt i.base kq) + 1) 0 = .error e := by
        simpa [refBytes] using hscan
      have hsc : ModelFull.stringCoreFull i.base (ModelFull.epAt i.base kq) (ModelFull.epAt i.base (kq + 1)) kexit s =
          invOut s kexit reason off := by
        simp [ModelFull.stringCoreFull, hc, hbvsom]
      rw [hsc]
      dsimp only [invOut]
      refine ⟨rejectOf (ModelFull.epAt i.base kq) e, ?_, ?_⟩
      · have hkeyfail : LeanLLVM.JSON.parseKey (refBytes i s) (ModelFull.epAt i.base kq) =
            .fail (.invalid (rejectOf (ModelFull.epAt i.base kq) e)) := by
          unfold LeanLLVM.JSON.parseKey
          split
          · split
            · rename_i e' hse
              rw [hscan'] at hse
              injection hse with he
              rw [he] <;> rfl
            · rename_i cs' stop' hse
              rw [hscan'] at hse
              cases hse
          · simp_all (config := { decide := true })
        rw [parseValue_quote_eq hlook, parseString_eq, hkeyfail] <;> rfl
      · intro hbse hexact
        obtain ⟨hspan, hwf⟩ := hbse kq hkq hp hout hquote
        exact body_pin_of_spanOk hspan hwf hbvsom hscan' hexact
  · unfold BodyVerdictAt at hbv
    rw [if_neg hc] at hbv
    obtain ⟨e, hscan⟩ := hbv
    have hscan' : scanCharsEnd (refBytes i s) ((ModelFull.epAt i.base kq) + 1) 0 = .error e := by
      simpa [refBytes] using hscan
    have hsc : ModelFull.stringCoreFull i.base (ModelFull.epAt i.base kq) (ModelFull.epAt i.base (kq + 1)) kexit s =
        invOut s kexit .unexpectedEnd (ModelFull.epAt i.base kq) := by
      simp [ModelFull.stringCoreFull, hc]
    rw [hsc]
    dsimp only [invOut]
    refine ⟨rejectOf (ModelFull.epAt i.base kq) e, ?_, ?_⟩
    · have hkeyfail : LeanLLVM.JSON.parseKey (refBytes i s) (ModelFull.epAt i.base kq) =
          .fail (.invalid (rejectOf (ModelFull.epAt i.base kq) e)) := by
        unfold LeanLLVM.JSON.parseKey
        split
        · split
          · rename_i e' hse
            rw [hscan'] at hse
            injection hse with he
            rw [he] <;> rfl
          · rename_i cs' stop' hse
            rw [hscan'] at hse
            cases hse
        · simp_all (config := { decide := true })
      rw [parseValue_quote_eq hlook, parseString_eq, hkeyfail] <;> rfl
    · intro hbse _
      obtain ⟨hspan, -⟩ := hbse kq hkq hp hout hquote
      exact absurd hspan.2.2.1 hc

/-! ## Witnesses -/

/-- `"abc"`. -/
def stringWitnessDoc : List Nat := [0x22, 0x61, 0x62, 0x63, 0x22]

def stringWitnessState : PhaseState :=
  { doc := stringWitnessDoc, win := stringWitnessDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def stringWitnessBase : PhaseInput :=
  { n := 5, ep := entryArray stringWitnessDoc 5, xp := [], nxp := 0,
    depthLimit := Limits.default.maxDepth }

/-- The model accepts `"abc"` with `TAG_STRING 0 5`. -/
theorem stringCore_witness_ok :
    (stringCoreFull stringWitnessBase 0 4 1 stringWitnessState).res = .ok := by
  with_unfolding_all rfl

theorem stringCore_witness_tape :
    (stringCoreFull stringWitnessBase 0 4 1 stringWitnessState).state.tape =
      [packedWord TAG_STRING 0 5] := by
  with_unfolding_all rfl

/-- The reference parse at the opening quote of `"abc"` is the string token
`⟨0, 5⟩` at `next = 5`. -/
theorem parseKey_witness_abc :
    LeanLLVM.JSON.parseKey (docView stringWitnessDoc 5) 0 =
      .done { token := Token.string ⟨0, 5⟩, name := [0x61, 0x62, 0x63], next := 5,
              consumed := by decide } := by
  with_unfolding_all rfl

/-- `"a\q"`: the model body is invalid and the reference scan fails. -/
theorem parseKey_witness_bad_escape :
    ∃ e, LeanLLVM.JSON.parseKey (docView [0x22, 0x61, 0x5C, 0x71, 0x22] 5) 0 =
      .fail (.invalid e) := by
  exact ⟨_, by with_unfolding_all rfl⟩

/-- `"abc` unterminated: the reference scan fails. -/
theorem parseKey_witness_unterminated :
    ∃ e, LeanLLVM.JSON.parseKey (docView [0x22, 0x61, 0x62, 0x63] 4) 0 =
      .fail (.invalid e) := by
  exact ⟨_, by with_unfolding_all rfl⟩

end Zjson.ParserProof.ReferenceFull

#print axioms Zjson.ParserProof.ReferenceFull.parseValue_quote_eq
#print axioms Zjson.ParserProof.ReferenceFull.parseString_eq
#print axioms Zjson.ParserProof.ReferenceFull.stringCore_parseKey_agrees
#print axioms Zjson.ParserProof.ReferenceFull.stringCore_parseValue_agrees
#print axioms Zjson.ParserProof.ReferenceFull.stringWitnessDoc
#print axioms Zjson.ParserProof.ReferenceFull.stringWitnessState
#print axioms Zjson.ParserProof.ReferenceFull.stringWitnessBase
#print axioms Zjson.ParserProof.ReferenceFull.stringCore_witness_ok
#print axioms Zjson.ParserProof.ReferenceFull.stringCore_witness_tape
#print axioms Zjson.ParserProof.ReferenceFull.parseKey_witness_abc
#print axioms Zjson.ParserProof.ReferenceFull.parseKey_witness_bad_escape
#print axioms Zjson.ParserProof.ReferenceFull.parseKey_witness_unterminated
