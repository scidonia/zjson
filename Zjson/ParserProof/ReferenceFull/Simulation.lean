/-
# O9/O10: the six-frame value/container simulation

The value dispatch and the five container frames of the pinned walk against the
reference's inline value/container branches. The six outcome relations are the
O9/O10 interface: the ok case pins the tape, the count, the step and the exit
cursor; the invalid case is a same-node reference failure (the value frame also
has a reference value that succeeds at a strict prefix with a scalar residue);
the limit case is reference `depthExceeded` with the offset below `n`; the
abort case is impossible.

Two staging hypotheses are carried by the statements, both forced by
counterexamples recorded as kernel-checked witnesses in this module:

* `arrayLoop_sim` and `objectLoop_sim` carry the outside-string carry at their
  first entry. The loop dispatches the value frame at `epAt k`, and a closing
  quote is an entry with the carry inside; without the hypothesis the model
  accepts `[0x22,0x22,0x80,0x5D]` at `k = 1` while the reference fails
  (`arrayLoop_hout_needed`; the object analogue is `objectLoop_hout_needed`).
* all six frames carry the frame's base tie (`vi.base = i.base`,
  `ci.base = i.base`), which every call site builds by `rfl`.

The scalar leaf's ok case does not expose `s'.count ≤ ks`; the value frame
derives it from `scalarFull_room` (`AbortFree`) and `scalarFull_k`.
-/
import Zjson.ParserProof.ReferenceFull.StringLeaf
import Zjson.ParserProof.ReferenceFull.ScalarLeaf
import Zjson.ParserProof.ReferenceFull.FuelAdequacy
import Zjson.ParserProof.ReferenceFull.AbortFree
import Zjson.ParserProof.ReferenceFull.ScalarBridge

set_option maxHeartbeats 16000000
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM
open LeanLLVM.JSON
open LeanLLVM.Refinement.JsonScanSpec
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Stage1
open Zjson.JsonSurface.Writer (packedWord)


/-! ## The six relations -/

/-- The value frame: `vi.p` is the entry before `vi.k`, `vi.ip` is the entry at
`vi.k`, and `vi.p` is outside a string. The invalid case has two shapes: a
same-node reference failure, or a reference value parse that succeeds at a
strict prefix of the next entry with a scalar residue. -/
def ValueAgrees (i : EntryInput) (s : PhaseState) (f : Nat)
    (vi : ValueInput) (ir : Nat) : Prop :=
  match ModelFull.valueAtFull f vi s with
  | ⟨s', ks, .ok⟩ =>
      ∃ pv : LeanLLVM.JSON.Parsed vi.p,
        LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
        ModelFull.Step s s' ∧
        s'.tape = s.tape ++ packedTokens pv.tokens ∧
        s'.count = s.count + pv.tokens.length ∧
        s'.count ≤ ks ∧
        ModelFull.epAt i.base ks = skipFrom (refBytes i s) pv.next
  | ⟨s', ks, .invalid⟩ =>
      (∃ e, LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .fail (.invalid e) ∧
        DiagOK i s s'.error (.invalid e)) ∨
      (∃ pv : LeanLLVM.JSON.Parsed vi.p,
        LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .done pv ∧
        pv.next < ModelFull.epAt i.base vi.k ∧
        pv.next = tokenEnd s.doc i.base.n vi.p ∧
        docScalar (docU8 s.doc i.base.n) vi.p = true ∧
        ModelFull.scalarStart (s.doc.getD vi.p 0) = true ∧
        docScalar (docU8 s.doc i.base.n) pv.next = true)
  | ⟨s', ks, .limit⟩ =>
      ∃ off, off < i.base.n ∧
        LeanLLVM.JSON.parseValue (refBytes i s) vi.p ir = .fail .depthExceeded
  | ⟨_, _, .aborted⟩ => False

/-- The array body (after the opening bracket) against the reference inline body. -/
def ArrayLoopAgrees (i : EntryInput) (s : PhaseState) (f : Nat)
    (ci : ContainerInput) (k ir : Nat) : Prop :=
  match ModelFull.arrayLoopFull f ci s k with
  | ⟨s', ks, .ok⟩ =>
      ∃ r : RefInside (ModelFull.epAt i.base k),
        refArrayInside (refBytes i s) (ModelFull.epAt i.base k) ir = .done r ∧
        ModelFull.Step s s' ∧
        s'.tape = s.tape ++ packedTokens r.tokens ∧
        s'.count = s.count + r.tokens.length ∧
        s'.count ≤ ks ∧
        ModelFull.epAt i.base ks = skipFrom (refBytes i s) r.next
  | ⟨s', ks, .invalid⟩ =>
      ∃ e, refArrayInside (refBytes i s) (ModelFull.epAt i.base k) ir =
        .fail (.invalid e) ∧ DiagOK i s s'.error (.invalid e)
  | ⟨s', ks, .limit⟩ =>
      ∃ off, off < i.base.n ∧
        refArrayInside (refBytes i s) (ModelFull.epAt i.base k) ir =
          .fail .depthExceeded
  | ⟨_, _, .aborted⟩ => False

def ObjectLoopAgrees (i : EntryInput) (s : PhaseState) (f : Nat)
    (ci : ContainerInput) (k ir : Nat) : Prop :=
  match ModelFull.objectLoopFull f ci s k with
  | ⟨s', ks, .ok⟩ =>
      ∃ r : RefInside (ModelFull.epAt i.base k),
        refObjectInside (refBytes i s) (ModelFull.epAt i.base k) ir = .done r ∧
        ModelFull.Step s s' ∧
        s'.tape = s.tape ++ packedTokens r.tokens ∧
        s'.count = s.count + r.tokens.length ∧
        s'.count ≤ ks ∧
        ModelFull.epAt i.base ks = skipFrom (refBytes i s) r.next
  | ⟨s', ks, .invalid⟩ =>
      ∃ e, refObjectInside (refBytes i s) (ModelFull.epAt i.base k) ir =
        .fail (.invalid e) ∧ DiagOK i s s'.error (.invalid e)
  | ⟨s', ks, .limit⟩ =>
      ∃ off, off < i.base.n ∧
        refObjectInside (refBytes i s) (ModelFull.epAt i.base k) ir =
          .fail .depthExceeded
  | ⟨_, _, .aborted⟩ => False

/-- The element tail plus close; `raw` is the reference cursor, `epAt k = skipFrom raw`. -/
def ArrayAfterAgrees (i : EntryInput) (s : PhaseState) (f : Nat)
    (ci : ContainerInput) (k raw ir : Nat) : Prop :=
  match ModelFull.arrayAfterFull f ci s k with
  | ⟨s', ks, .ok⟩ =>
      ∃ r : RefElemsAfter raw,
        refElemsAfter (refBytes i s) raw ir = .done r ∧
        ModelFull.Step s s' ∧
        s'.tape = s.tape ++ packedTokens r.tokens ∧
        s'.count = s.count + r.tokens.length ∧
        s'.count ≤ ks ∧
        ModelFull.epAt i.base ks = skipFrom (refBytes i s) r.next
  | ⟨s', ks, .invalid⟩ =>
      ∃ e, refElemsAfter (refBytes i s) raw ir = .fail (.invalid e) ∧
        DiagOK i s s'.error (.invalid e)
  | ⟨s', ks, .limit⟩ =>
      ∃ off, off < i.base.n ∧ refElemsAfter (refBytes i s) raw ir = .fail .depthExceeded
  | ⟨_, _, .aborted⟩ => False

def ObjectAfterAgrees (i : EntryInput) (s : PhaseState) (f : Nat)
    (ci : ContainerInput) (k raw ir : Nat) : Prop :=
  match ModelFull.objectAfterFull f ci s k with
  | ⟨s', ks, .ok⟩ =>
      ∃ r : RefMembersAfter raw,
        refMembersAfter (refBytes i s) raw ir = .done r ∧
        ModelFull.Step s s' ∧
        s'.tape = s.tape ++ packedTokens r.tokens ∧
        s'.count = s.count + r.tokens.length ∧
        s'.count ≤ ks ∧
        ModelFull.epAt i.base ks = skipFrom (refBytes i s) r.next
  | ⟨s', ks, .invalid⟩ =>
      ∃ e, refMembersAfter (refBytes i s) raw ir = .fail (.invalid e) ∧
        DiagOK i s s'.error (.invalid e)
  | ⟨s', ks, .limit⟩ =>
      ∃ off, off < i.base.n ∧ refMembersAfter (refBytes i s) raw ir = .fail .depthExceeded
  | ⟨_, _, .aborted⟩ => False

/-- One member: key, colon, value, member tail, close. -/
def ObjectKeyAgrees (i : EntryInput) (s : PhaseState) (f : Nat)
    (ci : ContainerInput) (k quote : Nat) (ir : Nat) : Prop :=
  match ModelFull.objectKeyFull f ci s k quote with
  | ⟨s', ks, .ok⟩ =>
      ∃ r : RefMember quote,
        refObjectMember (refBytes i s) quote ir = .done r ∧
        ModelFull.Step s s' ∧
        s'.tape = s.tape ++ packedTokens r.tokens ∧
        s'.count = s.count + r.tokens.length ∧
        s'.count ≤ ks ∧
        ModelFull.epAt i.base ks = skipFrom (refBytes i s) r.next
  | ⟨s', ks, .invalid⟩ =>
      ∃ e, refObjectMember (refBytes i s) quote ir = .fail (.invalid e) ∧
        DiagOK i s s'.error (.invalid e)
  | ⟨s', ks, .limit⟩ =>
      ∃ off, off < i.base.n ∧ refObjectMember (refBytes i s) quote ir =
        .fail .depthExceeded
  | ⟨_, _, .aborted⟩ => False

/-! ## The per-frame measures -/

def valueMeasure (i : EntryInput) (vi : ValueInput) : Nat :=
  2 * (i.base.n - vi.p) + 1

def arrayLoopMeasure (i : EntryInput) (k : Nat) : Nat :=
  2 * (i.base.n - ModelFull.epAt i.base k) + 2

def objectLoopMeasure (i : EntryInput) (k : Nat) : Nat :=
  2 * (i.base.n - ModelFull.epAt i.base k) + 2

def arrayAfterMeasure (i : EntryInput) (k : Nat) : Nat :=
  2 * (i.base.n - ModelFull.epAt i.base k) + 1

def objectAfterMeasure (i : EntryInput) (k : Nat) : Nat :=
  2 * (i.base.n - ModelFull.epAt i.base k) + 1

def objectKeyMeasure (i : EntryInput) (k : Nat) : Nat :=
  2 * (i.base.n - ModelFull.epAt i.base (k - 1)) + 1

/-! ## Support: the document view and the byte bridge -/

theorem refBytes_length {i : EntryInput} {s : PhaseState} (h : SimInv i s) :
    (refBytes i s).length = i.base.n := by
  rw [refBytes_eq_literal]
  rw [ByteString.length_eq_size, ByteString.size_literal, docU8_length,
    Nat.min_eq_left h.docLen]

theorem refBytes_eq_of_step {i : EntryInput} {s s' : PhaseState}
    (hs : ModelFull.Step s s') : refBytes i s' = refBytes i s := by
  obtain ⟨hd, _hw, _hc, _ha⟩ := hs.frame
  unfold refBytes docView
  rw [hd]

theorem bodyOracle_of_step {i : EntryInput} {s s' : PhaseState}
    (h : BodyOracle i s) (hs : ModelFull.Step s s') : BodyOracle i s' := by
  obtain ⟨hd, _hw, _hc, _ha⟩ := hs.frame
  unfold BodyOracle at h ⊢
  intro k hk hout hq
  rw [hd] at hout hq ⊢
  exact h k hk hout hq

/-- A below-`n` document byte is the corresponding reference byte. -/
theorem refBytes_lookup {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {p c : Nat} (hp : p < i.base.n) (hc : c < 256) :
    (refBytes i s)[p]? = some (UInt8.ofNat c) ↔ s.doc.getD p 0 = c :=
  refBytes_getElem? h hp hc

/-- The reference lookup of a covered byte, as an equation. -/
theorem refBytes_getElem?_of_doc {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {p c : Nat} (hp : p < i.base.n) (hc : c < 256) (hbyte : s.doc.getD p 0 = c) :
    (refBytes i s)[p]? = some (UInt8.ofNat c) :=
  (refBytes_getElem? h hp hc).mpr hbyte

/-- The reference byte test of a covered byte. -/
theorem byteAtB_refBytes {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {p c : Nat} (hp : p < i.base.n) (hc : c < 256) :
    ByteAtB (refBytes i s) p (UInt8.ofNat c) = true ↔ s.doc.getD p 0 = c := by
  rw [byteAtB_eq_true_iff]
  exact refBytes_getElem? h hp hc

/-- A document byte different from `d` fails the reference test for `d`. -/
theorem byteAtB_refBytes_false {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {p c d : Nat} (hp : p < i.base.n) (hc : c < 256) (hd : d < 256)
    (hbyte : s.doc.getD p 0 = c) (hcd : c ≠ d) :
    ByteAtB (refBytes i s) p (UInt8.ofNat d) = false := by
  rw [byteAtB_eq_false_iff]
  intro hsome
  have hsome' : (refBytes i s)[p]? = some (UInt8.ofNat c) :=
    (refBytes_getElem? h hp hc).mpr hbyte
  have heq : UInt8.ofNat d = UInt8.ofNat c := Option.some.inj (hsome.symm.trans hsome')
  exact hcd ((Zjson.ParserProof.Reference.ofNat_eq_iff hd hc).mp heq).symm

/-- A byte at or past the logical length is absent from the reference view. -/
theorem refBytes_getElem?_none {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {p : Nat} (hp : i.base.n ≤ p) : (refBytes i s)[p]? = none := by
  rw [refBytes_eq_literal, literal_getElem?]
  apply List.getElem?_eq_none
  rw [docU8_length, Nat.min_eq_left h.docLen]
  exact hp

/-! ## Support: the reference tails at a non-comma head -/

theorem parseElemsTail_of_not_comma {bs : Bytes} {raw ir : Nat} {c : UInt8}
    (hb : bs[skipFrom bs raw]? = some c) (hc : c ≠ 0x2C) :
    parseElemsTail bs raw ir =
      .done ({ tokens := [], values := [], next := skipFrom bs raw,
               moved := skipFrom_ge bs raw } : ArrayTail raw) := by
  rw [parseElemsTail.eq_def]
  split
  · rename_i h'
    exact absurd (Option.some.inj (hb.symm.trans h')) hc
  · rfl

theorem parseMembersTail_of_not_comma {bs : Bytes} {raw ir : Nat} {c : UInt8}
    (hb : bs[skipFrom bs raw]? = some c) (hc : c ≠ 0x2C) :
    parseMembersTail bs raw ir =
      .done ({ tokens := [], members := [], next := skipFrom bs raw,
               moved := skipFrom_ge bs raw } : ObjectTail raw) := by
  rw [parseMembersTail.eq_def]
  split
  · rename_i h'
    exact absurd (Option.some.inj (hb.symm.trans h')) hc
  · rfl

theorem parseElemsTail_of_none {bs : Bytes} {raw ir : Nat}
    (hb : bs[skipFrom bs raw]? = none) :
    parseElemsTail bs raw ir =
      .done ({ tokens := [], values := [], next := skipFrom bs raw,
               moved := skipFrom_ge bs raw } : ArrayTail raw) := by
  rw [parseElemsTail.eq_def]
  split
  · rename_i h'
    rw [hb] at h'
    cases h'
  · rfl

theorem parseMembersTail_of_none {bs : Bytes} {raw ir : Nat}
    (hb : bs[skipFrom bs raw]? = none) :
    parseMembersTail bs raw ir =
      .done ({ tokens := [], members := [], next := skipFrom bs raw,
               moved := skipFrom_ge bs raw } : ObjectTail raw) := by
  rw [parseMembersTail.eq_def]
  split
  · rename_i h'
    rw [hb] at h'
    cases h'
  · rfl

/-- The element tail at a comma head: the comma, the value, and the recursive
tail.  Stated so the caller can rewrite the reference tail without unfolding
the termination proof. -/
theorem parseElemsTail_comma {bs : Bytes} {raw ir : Nat}
    (hb : bs[skipFrom bs raw]? = some 0x2C) :
    parseElemsTail bs raw ir =
      match parseValue bs (skipFrom bs (skipFrom bs raw + 1)) ir with
      | .fail e => .fail e
      | .done pv =>
        match parseElemsTail bs pv.next ir with
        | .fail e => .fail e
        | .done t =>
          .done { tokens := Token.punct Punct.comma ⟨skipFrom bs raw, skipFrom bs raw + 1⟩ ::
                     pv.tokens ++ t.tokens,
                  values := pv.value :: t.values, next := t.next,
                  moved := by
                    have h1 := skipFrom_ge bs raw
                    have h2 := skipFrom_ge bs (skipFrom bs raw + 1)
                    have h3 := pv.consumed
                    have h4 := t.moved
                    omega } := by
  rw [parseElemsTail.eq_def]
  split
  · rfl
  · rename_i hother
    exact absurd hb hother

theorem parseMembersTail_comma {bs : Bytes} {raw ir : Nat}
    (hb : bs[skipFrom bs raw]? = some 0x2C) :
    parseMembersTail bs raw ir =
      match parseKey bs (skipFrom bs (skipFrom bs raw + 1)) with
      | .fail e => .fail e
      | .done k =>
        if !ByteAtB bs (skipFrom bs k.next) 0x3A then
          .fail (.invalid (.expectedColon (skipFrom bs k.next)))
        else
          match parseValue bs (skipFrom bs (skipFrom bs k.next + 1)) ir with
          | .fail e => .fail e
          | .done pv =>
            match parseMembersTail bs pv.next ir with
            | .fail e => .fail e
            | .done t =>
              .done { tokens := Token.punct Punct.comma ⟨skipFrom bs raw, skipFrom bs raw + 1⟩ ::
                         k.token ::
                         [Token.punct Punct.colon ⟨skipFrom bs k.next, skipFrom bs k.next + 1⟩] ++
                         pv.tokens ++ t.tokens,
                      members := (k.name, pv.value) :: t.members, next := t.next,
                      moved := by
                        have h1 := skipFrom_ge bs raw
                        have h2 := skipFrom_ge bs (skipFrom bs raw + 1)
                        have h3 := k.consumed
                        have h4 := skipFrom_ge bs k.next
                        have h5 := skipFrom_ge bs (skipFrom bs k.next + 1)
                        have h6 := pv.consumed
                        have h7 := t.moved
                        omega } := by
  rw [parseMembersTail.eq_def]
  split
  · rfl
  · rename_i hother
    exact absurd hb hother

theorem parseValue_none {bs : Bytes} {i depth : Nat} (h : bs[i]? = none) :
    parseValue bs i depth = .fail (.invalid (.unexpectedEnd i)) := by
  rw [parseValue.eq_1]
  split
  · rfl
  all_goals
    exfalso
    simp_all

theorem parseKey_of_not_quote {bs : Bytes} {i : Nat} {c : UInt8}
    (hb : bs[i]? = some c) (hc : c ≠ 0x22) :
    parseKey bs i = .fail (.invalid (.unexpectedByte i c)) := by
  unfold parseKey
  split
  · rename_i h'
    exact absurd (Option.some.inj (hb.symm.trans h')) hc
  · rw [hb]; rfl

theorem parseKey_of_none {bs : Bytes} {i : Nat} (hb : bs[i]? = none) :
    parseKey bs i = .fail (.invalid (.unexpectedByte i 0)) := by
  unfold parseKey
  split
  · rename_i h'
    rw [hb] at h'
    cases h'
  · rw [hb]; rfl

/-! ## Support: the diagnostic obligation under a document change -/

/-- The diagnostic obligation depends on the pre-state only through its document:
`DiagOK` and `BodySpansExact` read `s.doc` alone. -/
theorem diagOK_doc {i : EntryInput} {s s' : PhaseState} (h : s'.doc = s.doc)
    {m : Option LoadsError} {e : ParseError} (hd : DiagOK i s' m e) :
    DiagOK i s m e := by
  intro hb he
  have hb' : BodySpansExact i s' := by
    intro k hk hlt hout hbyte
    have h1 := hb k hk hlt (by rw [← h]; exact hout) (by rw [← h]; exact hbyte)
    simpa [h] using h1
  simpa [h] using hd hb' he

/-! ## Support: inversion of the reference helpers -/

theorem refElemsAfter_fail_of_tail_fail {bs : Bytes} {raw ir : Nat} {e : ParseError}
    (h : parseElemsTail bs raw ir = .fail e) : refElemsAfter bs raw ir = .fail e := by
  unfold refElemsAfter
  rw [h]

theorem refMembersAfter_fail_of_tail_fail {bs : Bytes} {raw ir : Nat} {e : ParseError}
    (h : parseMembersTail bs raw ir = .fail e) : refMembersAfter bs raw ir = .fail e := by
  unfold refMembersAfter
  rw [h]

theorem refElemsAfter_done_spec {bs : Bytes} {raw ir : Nat} {r : RefElemsAfter raw}
    (h : refElemsAfter bs raw ir = .done r) :
    ∃ t : ArrayTail raw,
      parseElemsTail bs raw ir = .done t ∧
      ByteAtB bs t.next 0x5D = true ∧
      r.tokens = t.tokens ++ [Token.punct Punct.closeBracket ⟨t.next, t.next + 1⟩] ∧
      r.values = t.values ∧ r.next = t.next + 1 := by
  unfold refElemsAfter at h
  cases ht : parseElemsTail bs raw ir with
  | fail e => rw [ht] at h; cases h
  | done t =>
    rw [ht] at h
    dsimp only at h
    by_cases hc : ByteAtB bs t.next 0x5D = true
    · rw [if_pos hc] at h
      cases h
      exact ⟨t, rfl, hc, rfl, rfl, rfl⟩
    · rw [if_neg hc] at h
      cases h

/-- A depth-limit failure of the recursive element tail propagates unchanged
through the comma. -/
theorem refElemsAfter_comma_limit {bs : Bytes} {raw ir : Nat}
    {pv : Parsed (skipFrom bs (skipFrom bs raw + 1))}
    (hcomma : bs[skipFrom bs raw]? = some 0x2C)
    (hval : parseValue bs (skipFrom bs (skipFrom bs raw + 1)) ir = .done pv)
    (hfail : refElemsAfter bs pv.next ir = .fail .depthExceeded) :
    refElemsAfter bs raw ir = .fail .depthExceeded := by
  unfold refElemsAfter at hfail ⊢
  rw [parseElemsTail_comma hcomma]
  simp only [hval]
  cases ht : parseElemsTail bs pv.next ir with
  | fail e' =>
    rw [ht] at hfail
    injection hfail with he'
    simp only [ht, he']
  | done t =>
    rw [ht] at hfail
    dsimp only at hfail
    by_cases hc : ByteAtB bs t.next 0x5D = true
    · rw [if_pos hc] at hfail
      cases hfail
    · rw [if_neg hc] at hfail
      cases hfail

theorem refMembersAfter_done_spec {bs : Bytes} {raw ir : Nat} {r : RefMembersAfter raw}
    (h : refMembersAfter bs raw ir = .done r) :
    ∃ t : ObjectTail raw,
      parseMembersTail bs raw ir = .done t ∧
      ByteAtB bs t.next 0x7D = true ∧
      r.tokens = t.tokens ++ [Token.punct Punct.closeBrace ⟨t.next, t.next + 1⟩] ∧
      r.members = t.members ∧ r.next = t.next + 1 := by
  unfold refMembersAfter at h
  cases ht : parseMembersTail bs raw ir with
  | fail e => rw [ht] at h; cases h
  | done t =>
    rw [ht] at h
    dsimp only at h
    by_cases hc : ByteAtB bs t.next 0x7D = true
    · rw [if_pos hc] at h
      cases h
      exact ⟨t, rfl, hc, rfl, rfl, rfl⟩
    · rw [if_neg hc] at h
      cases h

theorem refElemsAfter_fail_of_scalar {bs : Bytes} {raw ir : Nat} {c : UInt8}
    (hb : bs[raw]? = some c) (hsp : IsSpaceB c = false)
    (hc : c ≠ 0x2C) (hcl : c ≠ 0x5D) :
    refElemsAfter bs raw ir =
      .fail (.invalid (.expectedCloseBracket (skipFrom bs raw))) := by
  have hskip : skipFrom bs raw = raw := skipFrom_eq_self_of_not_space hb hsp
  have hlook : bs[skipFrom bs raw]? = some c := by rw [hskip]; exact hb
  have htail := parseElemsTail_of_not_comma (ir := ir) hlook hc
  have hclose : ByteAtB bs (skipFrom bs raw) 0x5D = false := by
    rw [byteAtB_eq_false_iff]
    intro hsome
    rw [hskip] at hsome
    exact hcl (Option.some.inj (hb.symm.trans hsome))
  unfold refElemsAfter
  rw [htail]
  dsimp only
  rw [if_neg (by rw [hclose]; simp)]

theorem refMembersAfter_fail_of_scalar {bs : Bytes} {raw ir : Nat} {c : UInt8}
    (hb : bs[raw]? = some c) (hsp : IsSpaceB c = false)
    (hc : c ≠ 0x2C) (hcl : c ≠ 0x7D) :
    refMembersAfter bs raw ir =
      .fail (.invalid (.expectedCloseBrace (skipFrom bs raw))) := by
  have hskip : skipFrom bs raw = raw := skipFrom_eq_self_of_not_space hb hsp
  have hlook : bs[skipFrom bs raw]? = some c := by rw [hskip]; exact hb
  have htail := parseMembersTail_of_not_comma (ir := ir) hlook hc
  have hclose : ByteAtB bs (skipFrom bs raw) 0x7D = false := by
    rw [byteAtB_eq_false_iff]
    intro hsome
    rw [hskip] at hsome
    exact hcl (Option.some.inj (hb.symm.trans hsome))
  unfold refMembersAfter
  rw [htail]
  dsimp only
  rw [if_neg (by rw [hclose]; simp)]

theorem refArrayInside_done_spec {bs : Bytes} {first ir : Nat} {r : RefInside first}
    (h : refArrayInside bs first ir = .done r) :
    (ByteAtB bs first 0x5D = true ∧
      r.tokens = [Token.punct Punct.closeBracket ⟨first, first + 1⟩] ∧
      r.value = .array [] ∧ r.next = first + 1) ∨
    (∃ (pv : Parsed first) (t : ArrayTail pv.next),
      parseValue bs first ir = .done pv ∧
      parseElemsTail bs pv.next ir = .done t ∧
      ByteAtB bs t.next 0x5D = true ∧
      r.tokens = pv.tokens ++ (t.tokens ++ [Token.punct Punct.closeBracket ⟨t.next, t.next + 1⟩]) ∧
      r.value = .array (pv.value :: t.values) ∧ r.next = t.next + 1) := by
  unfold refArrayInside at h
  split at h
  · rename_i hB
    cases h
    exact Or.inl ⟨hB, rfl, rfl, rfl⟩
  · rename_i hB
    cases hpv : parseValue bs first ir with
    | fail e => rw [hpv] at h; cases h
    | done pv =>
      rw [hpv] at h
      dsimp only at h
      cases hra : refElemsAfter bs pv.next ir with
      | fail e => rw [hra] at h; cases h
      | done r' =>
        rw [hra] at h
        dsimp only at h
        cases h
        obtain ⟨t, ht, hclose, htok, hval, hnext⟩ := refElemsAfter_done_spec hra
        refine Or.inr ⟨pv, t, rfl, ht, hclose, ?_, ?_, hnext⟩
        · simp only [htok]
        · simp only [hval]

theorem refObjectMember_done_spec {bs : Bytes} {quote ir : Nat} {r : RefMember quote}
    (h : refObjectMember bs quote ir = .done r) :
    ∃ (kref : Key quote) (pv : Parsed (skipFrom bs (skipFrom bs kref.next + 1)))
      (t : ObjectTail pv.next),
      parseKey bs quote = .done kref ∧
      ByteAtB bs (skipFrom bs kref.next) 0x3A = true ∧
      parseValue bs (skipFrom bs (skipFrom bs kref.next + 1)) ir = .done pv ∧
      parseMembersTail bs pv.next ir = .done t ∧
      ByteAtB bs t.next 0x7D = true ∧
      r.tokens = kref.token ::
        Token.punct Punct.colon ⟨skipFrom bs kref.next, skipFrom bs kref.next + 1⟩ ::
        (pv.tokens ++ (t.tokens ++ [Token.punct Punct.closeBrace ⟨t.next, t.next + 1⟩])) ∧
      r.members = (kref.name, pv.value) :: t.members ∧ r.next = t.next + 1 := by
  unfold refObjectMember at h
  cases hk : parseKey bs quote with
  | fail e => rw [hk] at h; cases h
  | done kref =>
    rw [hk] at h
    dsimp only at h
    by_cases hcolon : ByteAtB bs (skipFrom bs kref.next) 0x3A = true
    · rw [if_pos hcolon] at h
      cases hpv : parseValue bs (skipFrom bs (skipFrom bs kref.next + 1)) ir with
      | fail e => rw [hpv] at h; cases h
      | done pv =>
        rw [hpv] at h
        dsimp only at h
        cases hra : refMembersAfter bs pv.next ir with
        | fail e => rw [hra] at h; cases h
        | done r' =>
          rw [hra] at h
          dsimp only at h
          cases h
          obtain ⟨t, ht, hclose, htok, hmem, hnext⟩ := refMembersAfter_done_spec hra
          refine ⟨kref, pv, t, rfl, hcolon, hpv, ht, hclose, ?_, ?_, hnext⟩
          · simp only [htok]
            rfl
          · simp only [hmem]
    · rw [if_neg hcolon] at h
      cases h

theorem refObjectInside_done_spec {bs : Bytes} {first ir : Nat} {r : RefInside first}
    (h : refObjectInside bs first ir = .done r) :
    (ByteAtB bs first 0x7D = true ∧
      r.tokens = [Token.punct Punct.closeBrace ⟨first, first + 1⟩] ∧
      r.value = .object [] ∧ r.next = first + 1) ∨
    (∃ (kref : Key first) (pv : Parsed (skipFrom bs (skipFrom bs kref.next + 1)))
      (t : ObjectTail pv.next),
      parseKey bs first = .done kref ∧
      ByteAtB bs (skipFrom bs kref.next) 0x3A = true ∧
      parseValue bs (skipFrom bs (skipFrom bs kref.next + 1)) ir = .done pv ∧
      parseMembersTail bs pv.next ir = .done t ∧
      ByteAtB bs t.next 0x7D = true ∧
      r.tokens = kref.token ::
        Token.punct Punct.colon ⟨skipFrom bs kref.next, skipFrom bs kref.next + 1⟩ ::
        (pv.tokens ++ (t.tokens ++ [Token.punct Punct.closeBrace ⟨t.next, t.next + 1⟩])) ∧
      r.value = .object ((kref.name, pv.value) :: t.members) ∧
      r.next = t.next + 1) := by
  unfold refObjectInside at h
  split at h
  · rename_i hB
    cases h
    exact Or.inl ⟨hB, rfl, rfl, rfl⟩
  · rename_i hB
    cases hrm : refObjectMember bs first ir with
    | fail e => rw [hrm] at h; cases h
    | done r' =>
      rw [hrm] at h
      dsimp only at h
      cases h
      obtain ⟨kref, pv, t, hk, hcolon, hpv, ht, hclose, htok, hmem, hnext⟩ :=
        refObjectMember_done_spec hrm
      exact Or.inr ⟨kref, pv, t, hk, hcolon, hpv, ht, hclose, htok, by rw [hmem], hnext⟩


/-! ## Support: entry positions and the outside carry at delimiter successors -/

theorem docEntry_of_epAt {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n) :
    docEntry (docU8 s.doc i.base.n) p = true := by
  obtain ⟨hkL, hget⟩ := staged_index_real h hk hp
  have hmem : p ∈ stage1Positions (docU8 s.doc i.base.n) := by
    refine List.mem_iff_getElem.mpr ⟨k, hkL, ?_⟩
    have h' := hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL] at h'
    exact h'
  exact ((stage1Positions_mem_iff _ _).1 hmem).2

theorem alignCarry_outside_of_epAt_delim {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {k p : Nat} (hk : ModelFull.epAt i.base k = p) (hp : p < i.base.n)
    (hd : IsDelimB (alignByte (docU8 s.doc i.base.n) p) = true) :
    (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base (k + 1))).inside = false := by
  have hsucc := staged_succ_of_delim h hk hp hd
  have hlen : p < (docU8 s.doc i.base.n).length := by
    rw [docU8_length, Nat.min_eq_left h.docLen]
    exact hp
  have hentry := docEntry_of_epAt h hk hp
  have hout := alignCarry_outside_of_delim_successor (bs := docU8 s.doc i.base.n) hlen hentry hd
  rw [hsucc, refBytes_eq_literal]
  exact hout

theorem ofNat_ne_of_ne {c d : Nat} (hc : c < 256) (hd : d < 256) (h : c ≠ d) :
    UInt8.ofNat c ≠ UInt8.ofNat d := by
  intro hh
  exact h ((Zjson.ParserProof.Reference.ofNat_eq_iff hc hd).mp hh)

theorem scalarStart_byte_classes {c : Nat} (hc : c < 256) (hstart : scalarStart c = true) :
    IsQuoteB (UInt8.ofNat c) = false ∧ IsDelimB (UInt8.ofNat c) = false ∧
      IsSpaceB (UInt8.ofNat c) = false := by
  have hc' : c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨ c = 0x74 ∨ c = 0x66 ∨ c = 0x6E := by
    have := hstart
    unfold scalarStart at this
    simpa [decide_eq_true_eq] using this
  have hq : IsQuoteB (UInt8.ofNat c) = false := by
    rcases hc' with rfl | ⟨hlo, hhi⟩ | rfl | rfl | rfl
    · decide
    · rw [IsQuoteB, decide_eq_false_iff_not]
      exact ofNat_ne_of_ne (d := 0x22) hc (by decide) (by omega)
    · decide
    · decide
    · decide
  have hd : IsDelimB (UInt8.ofNat c) = false := by
    rcases hc' with rfl | ⟨hlo, hhi⟩ | rfl | rfl | rfl
    · decide
    · unfold IsDelimB
      simp only [Bool.or_eq_false_iff]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x2C) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x3A) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x7B) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x7D) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x5B) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x5D) hc (by decide) (by omega)
    · decide
    · decide
    · decide
  have hs : IsSpaceB (UInt8.ofNat c) = false := by
    rcases hc' with rfl | ⟨hlo, hhi⟩ | rfl | rfl | rfl
    · decide
    · unfold IsSpaceB
      simp only [Bool.or_eq_false_iff]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x20) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x09) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x0A) hc (by decide) (by omega)
      · rw [decide_eq_false_iff_not]
        exact ofNat_ne_of_ne (d := 0x0D) hc (by decide) (by omega)
    · decide
    · decide
    · decide
  exact ⟨hq, hd, hs⟩

theorem docScalar_of_scalarStart {bs : List UInt8} {p c : Nat}
    (hal : alignByte bs p = UInt8.ofNat c) (hc : c < 256)
    (hstart : scalarStart c = true) (hentry : docEntry bs p = true) :
    docScalar bs p = true := by
  obtain ⟨hq, hd, _hs⟩ := scalarStart_byte_classes hc hstart
  unfold docEntry isUnescapedQuote at hentry
  rw [hal, hq, hd] at hentry
  simp only [Bool.false_and, Bool.false_or] at hentry
  simp only [Bool.and_eq_true] at hentry
  exact hentry.1

theorem packedTokens_append (a b : List Token) :
    packedTokens (a ++ b) = packedTokens a ++ packedTokens b :=
  List.map_append

theorem packedTokens_cons (t : Token) (l : List Token) :
    packedTokens (t :: l) = packedToken t :: packedTokens l := rfl


/-! ## The bundled induction statement -/

/-- The six frame statements at one fuel level. The hypotheses are the staging
conditions each frame assumes; the relations are the outcome correspondences. -/
def SimAll (f : Nat) : Prop :=
  (∀ (i : EntryInput) (s : PhaseState) (vi : ValueInput) (ir : Nat),
      SimInv i s → BodyOracle i s → vi.base = i.base →
      valueFuelAt i.base.ep.length vi.k ≤ f →
      vi.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - vi.depth →
      1 ≤ vi.k →
      vi.p = ModelFull.epAt i.base (vi.k - 1) →
      vi.ip = ModelFull.epAt i.base vi.k →
      (alignCarry (docU8 s.doc i.base.n) vi.p).inside = false →
      s.count < vi.k →
      ValueAgrees i s f vi ir) ∧
  (∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      arrayLoopFuelAt i.base.ep.length k ≤ f →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
      s.count ≤ k →
      ArrayLoopAgrees i s f ci k ir) ∧
  (∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      objectLoopFuelAt i.base.ep.length k ≤ f →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
      s.count ≤ k →
      ObjectLoopAgrees i s f ci k ir) ∧
  (∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k raw ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      arrayAfterFuelAt i.base.ep.length k ≤ f →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      ModelFull.epAt i.base k = skipFrom (refBytes i s) raw →
      s.count ≤ k →
      ArrayAfterAgrees i s f ci k raw ir) ∧
  (∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k raw ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      objectAfterFuelAt i.base.ep.length k ≤ f →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      ModelFull.epAt i.base k = skipFrom (refBytes i s) raw →
      s.count ≤ k →
      ObjectAfterAgrees i s f ci k raw ir) ∧
  (∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k quote ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      objectKeyFuelAt i.base.ep.length k ≤ f →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      1 ≤ k →
      ModelFull.epAt i.base (k - 1) = quote →
      quote < i.base.n →
      s.doc.getD quote 0 = 0x22 →
      (alignCarry (docU8 s.doc i.base.n) quote).inside = false →
      s.count < k →
      ObjectKeyAgrees i s f ci k quote ir)


/-! ## Support: transport of the reference helpers across an index equality -/

theorem refObjectInside_done_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {r : RefInside a} (hr : refObjectInside bs a ir = .done r) :
    ∃ r' : RefInside b, refObjectInside bs b ir = .done r' ∧
      r'.tokens = r.tokens ∧ r'.value = r.value ∧ r'.next = r.next := by
  subst h
  exact ⟨r, hr, rfl, rfl, rfl⟩

theorem refObjectInside_fail_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {e : ParseError} (hr : refObjectInside bs a ir = .fail e) :
    refObjectInside bs b ir = .fail e := by
  subst h
  exact hr

theorem refArrayInside_done_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {r : RefInside a} (hr : refArrayInside bs a ir = .done r) :
    ∃ r' : RefInside b, refArrayInside bs b ir = .done r' ∧
      r'.tokens = r.tokens ∧ r'.value = r.value ∧ r'.next = r.next := by
  subst h
  exact ⟨r, hr, rfl, rfl, rfl⟩

theorem refArrayInside_fail_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {e : ParseError} (hr : refArrayInside bs a ir = .fail e) :
    refArrayInside bs b ir = .fail e := by
  subst h
  exact hr


/-! ## Support: scalar-start classes -/

theorem scalarStart_false_num {c : Nat} (hc : c < 256) (h : scalarStart c = false) :
    (decide (UInt8.ofNat c = 0x2D) || IsDigitB (UInt8.ofNat c)) = false := by
  have hc' : ¬(c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨ c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) := by
    simpa [scalarStart, decide_eq_true_eq] using h
  have h1 : decide (UInt8.ofNat c = 0x2D) = false := by
    rw [decide_eq_false_iff_not]
    intro hh
    exact hc' (Or.inl ((Zjson.ParserProof.Reference.ofNat_eq_iff hc
      (by decide : 0x2D < 256)).mp hh))
  have h2 : IsDigitB (UInt8.ofNat c) = false := by
    rw [← numDigit_eq_isDigitB hc, numDigit, decide_eq_false_iff_not]
    exact fun hh => hc' (Or.inr (Or.inl hh))
  rw [h1, h2]
  rfl

theorem scalarStart_false_lit {c : Nat} (hc : c < 256) (h : scalarStart c = false) :
    UInt8.ofNat c ≠ 0x74 ∧ UInt8.ofNat c ≠ 0x66 ∧ UInt8.ofNat c ≠ 0x6E := by
  have hc' : ¬(c = 0x2D ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨ c = 0x74 ∨ c = 0x66 ∨ c = 0x6E) := by
    simpa [scalarStart, decide_eq_true_eq] using h
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    exact hc' (Or.inr (Or.inr (Or.inl ((Zjson.ParserProof.Reference.ofNat_eq_iff hc
      (by decide : 0x74 < 256)).mp hh))))
  · intro hh
    exact hc' (Or.inr (Or.inr (Or.inr (Or.inl ((Zjson.ParserProof.Reference.ofNat_eq_iff hc
      (by decide : 0x66 < 256)).mp hh)))))
  · intro hh
    exact hc' (Or.inr (Or.inr (Or.inr (Or.inr ((Zjson.ParserProof.Reference.ofNat_eq_iff hc
      (by decide : 0x6E < 256)).mp hh)))))

/-! ## The value frame -/

theorem valueAt_succ (f : Nat) (IH : SimAll f) :
    ∀ (i : EntryInput) (s : PhaseState) (vi : ValueInput) (ir : Nat),
      SimInv i s → BodyOracle i s → vi.base = i.base →
      valueFuelAt i.base.ep.length vi.k ≤ f + 1 →
      vi.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - vi.depth →
      1 ≤ vi.k →
      vi.p = ModelFull.epAt i.base (vi.k - 1) →
      vi.ip = ModelFull.epAt i.base vi.k →
      (alignCarry (docU8 s.doc i.base.n) vi.p).inside = false →
      s.count < vi.k →
      ValueAgrees i s (f + 1) vi ir := by
  intro i s vi ir hinv hbody hbase hfuel hdepth hir hk1 hp hip hout hcount
  obtain ⟨vb, vp, vd, vk, vip⟩ := vi
  simp only at hbase
  subst hbase
  first | dsimp only at hp hip hdepth hir hk1 hout hcount hfuel | skip
  unfold ValueAgrees
  simp only [valueAtFull]
  by_cases h1 : i.base.n ≤ vp
  · rw [if_pos h1]
    have hle : vp ≤ i.base.n := by rw [hp]; exact epAt_le_n hinv.spec (vk - 1)
    refine Or.inl ⟨_, parseValue_none (refBytes_getElem?_none hinv (by omega)), ?_⟩
    intro _ he
    exact absurd he (by simp [ExactRowClass])
  · rw [if_neg h1]
    have hpn : vp < i.base.n := Nat.lt_of_not_le h1
    have hk1n : vk - 1 < i.base.n := epAt_lt_index hinv.spec hp.symm hpn
    have hcap : s.count < s.capacity :=
      count_lt_capacity s hinv.nMax hinv.capMax hk1n (by omega)
    by_cases h2 : s.doc.getD vp 0 = 0x7B
    · rw [if_pos h2]
      have hlook : (refBytes i s)[vp]? = some (UInt8.ofNat 0x7B) :=
        refBytes_getElem?_of_doc hinv hpn (by decide) h2
      have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) vp) = true := by
        rw [alignByte_eq_docU8_getD hinv hpn, h2]
        decide
      by_cases h3 : vd ≥ i.base.depthLimit
      · rw [if_pos h3]
        first | dsimp only | skip
        have hdge : vd = Limits.default.maxDepth := by
          have := h3
          rw [hinv.depthLimit] at this
          omega
        have hir0 : ir = 0 := by rw [hir, hdge]; simp
        exact ⟨vp, hpn, parseValue_brace_depth_zero hlook hir0⟩
      · rw [if_neg h3]
        first | dsimp only | skip
        by_cases h4 : (pushWord s (packedWord TAG_OPEN_OBJECT vp (vp + 1))).2 = true
        · rw [if_pos h4]
          first | dsimp only | skip
          have hdepth1 : vd + 1 ≤ Limits.default.maxDepth := by
            have := h3
            rw [hinv.depthLimit] at this
            omega
          have hir1 : ir - 1 = Limits.default.maxDepth - (vd + 1) := by
            rw [hir]; omega
          have hout' : (alignCarry (docU8 s.doc i.base.n)
              (ModelFull.epAt i.base vk)).inside = false :=
            by
              have h := alignCarry_outside_of_epAt_delim hinv hp.symm hpn hdelim
              rwa [Nat.sub_add_cancel hk1] at h
          have hfuel' : objectLoopFuelAt i.base.ep.length vk ≤ f := by
            have := valueFuelAt_loop i.base.ep.length vk
            omega
          have hcnt' : (pushWord s (packedWord TAG_OPEN_OBJECT vp (vp + 1))).1.count ≤ vk := by
            rw [pushWord_count_of_room s _ hcap]; omega
          have hstep_push : ModelFull.Step s
              (pushWord s (packedWord TAG_OPEN_OBJECT vp (vp + 1))).1 :=
            pushWord_step_true (Prod.ext rfl h4)
          have hdoc2 : (pushWord s (packedWord TAG_OPEN_OBJECT vp (vp + 1))).1.doc = s.doc :=
            hstep_push.frame.1
          have hloop := IH.2.2.1 i
            (pushWord s (packedWord TAG_OPEN_OBJECT vp (vp + 1))).1
            (⟨i.base, vd + 1⟩ : ContainerInput) vk (ir - 1)
            (simInv_of_step hinv hstep_push) (bodyOracle_of_step hbody hstep_push)
            rfl hfuel' hdepth1 hir1 (by rw [hdoc2]; exact hout') hcnt'
          unfold ObjectLoopAgrees at hloop
          cases hres : objectLoopFull f (⟨i.base, vd + 1⟩ : ContainerInput)
              (pushWord s (packedWord TAG_OPEN_OBJECT vp (vp + 1))).1 vk with
          | mk st' ks res =>
            rw [hres] at hloop
            first | dsimp only at hloop ⊢ | skip
            cases res with
            | ok =>
              obtain ⟨r, hri, hstep, htape, hcntr, hle, hexit⟩ := hloop
              rw [refBytes_eq_of_step hstep_push] at hri
              have hdne : ir ≠ 0 := by
                intro h0
                have hd0 : vd = Limits.default.maxDepth := by rw [hir] at h0; omega
                have hge : vd ≥ i.base.depthLimit := by rw [hinv.depthLimit]; omega
                exact h3 hge
              have hsucc_loop : ModelFull.epAt i.base vk =
                  skipFrom (refBytes i s) (vp + 1) := by
                have h := staged_succ_of_delim hinv (k := vk - 1) (p := vp) hp.symm hpn hdelim
                rwa [Nat.sub_add_cancel hk1] at h
              obtain ⟨r', hri', htok, hval, hnext⟩ :=
                refObjectInside_done_congr hsucc_loop hri
              have hbrace := parseValue_brace_eq (bs := refBytes i s) (i := vp) (depth := ir)
                hlook hdne
              rw [hbrace, hri']
              refine ⟨{ tokens := Token.punct Punct.openBrace ⟨vp, vp + 1⟩ :: r'.tokens,
                        value := r'.value, next := r'.next,
                        consumed := by
                          have hc' := r'.consumed
                          have := skipFrom_ge (refBytes i s) (vp + 1)
                          omega },
                rfl, ?_, ?_, ?_, ?_, ?_⟩
              · exact ModelFull.step_trans (pushWord_step_true (Prod.ext rfl h4)) hstep
              · rw [htape, (pushWord_tape_true (Prod.ext rfl h4)).1, htok]
                simp [packedTokens, packedToken, List.append_assoc]
              · rw [hcntr, (pushWord_tape_true (Prod.ext rfl h4)).2, htok]
                simp only [List.length_cons]
                omega
              · exact hle
              · rw [hexit, ← hnext]
                simp only [refBytes_eq_of_step (pushWord_step_true (Prod.ext rfl h4))]
            | invalid =>
              obtain ⟨e, he, hdiag⟩ := hloop
              rw [refBytes_eq_of_step hstep_push] at he
              have hdne : ir ≠ 0 := by
                intro h0
                have hd0 : vd = Limits.default.maxDepth := by rw [hir] at h0; omega
                have hge : vd ≥ i.base.depthLimit := by rw [hinv.depthLimit]; omega
                exact h3 hge
              have hsucc_loop : ModelFull.epAt i.base vk =
                  skipFrom (refBytes i s) (vp + 1) := by
                have h := staged_succ_of_delim hinv (k := vk - 1) (p := vp) hp.symm hpn hdelim
                rwa [Nat.sub_add_cancel hk1] at h
              have he' := refObjectInside_fail_congr hsucc_loop he
              have hbrace := parseValue_brace_eq (bs := refBytes i s) (i := vp) (depth := ir)
                hlook hdne
              rw [hbrace, he']
              first | dsimp only | skip
              exact Or.inl ⟨e, rfl, diagOK_doc hdoc2 hdiag⟩
            | limit =>
              obtain ⟨off, hoff, he⟩ := hloop
              rw [refBytes_eq_of_step hstep_push] at he
              have hdne : ir ≠ 0 := by
                intro h0
                have hd0 : vd = Limits.default.maxDepth := by rw [hir] at h0; omega
                have hge : vd ≥ i.base.depthLimit := by rw [hinv.depthLimit]; omega
                exact h3 hge
              have hsucc_loop : ModelFull.epAt i.base vk =
                  skipFrom (refBytes i s) (vp + 1) := by
                have h := staged_succ_of_delim hinv (k := vk - 1) (p := vp) hp.symm hpn hdelim
                rwa [Nat.sub_add_cancel hk1] at h
              have he' := refObjectInside_fail_congr hsucc_loop he
              have hbrace := parseValue_brace_eq (bs := refBytes i s) (i := vp) (depth := ir)
                hlook hdne
              rw [hbrace, he']
              first | dsimp only | skip
              exact ⟨off, hoff, rfl⟩
            | aborted => exact hloop
        · rw [if_neg h4]
          first | dsimp only | skip
          have hpush : (pushWord s (packedWord TAG_OPEN_OBJECT vp (vp + 1))).2 = true :=
            (pushWord_spec s _).1.mpr hcap
          exact absurd hpush h4
    · rw [if_neg h2]
      by_cases h5 : s.doc.getD vp 0 = 0x5B
      · rw [if_pos h5]
        have hlook : (refBytes i s)[vp]? = some (UInt8.ofNat 0x5B) :=
          refBytes_getElem?_of_doc hinv hpn (by decide) h5
        have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) vp) = true := by
          rw [alignByte_eq_docU8_getD hinv hpn, h5]
          decide
        by_cases h6 : vd ≥ i.base.depthLimit
        · rw [if_pos h6]
          first | dsimp only | skip
          have hdge : vd = Limits.default.maxDepth := by
            have := h6
            rw [hinv.depthLimit] at this
            omega
          have hir0 : ir = 0 := by rw [hir, hdge]; simp
          exact ⟨vp, hpn, parseValue_bracket_depth_zero hlook hir0⟩
        · rw [if_neg h6]
          first | dsimp only | skip
          by_cases h7 : (pushWord s (packedWord TAG_OPEN_ARRAY vp (vp + 1))).2 = true
          · rw [if_pos h7]
            first | dsimp only | skip
            have hdepth1 : vd + 1 ≤ Limits.default.maxDepth := by
              have := h6
              rw [hinv.depthLimit] at this
              omega
            have hir1 : ir - 1 = Limits.default.maxDepth - (vd + 1) := by
              rw [hir]; omega
            have hout' : (alignCarry (docU8 s.doc i.base.n)
                (ModelFull.epAt i.base vk)).inside = false :=
              by
              have h := alignCarry_outside_of_epAt_delim hinv hp.symm hpn hdelim
              rwa [Nat.sub_add_cancel hk1] at h
            have hfuel' : arrayLoopFuelAt i.base.ep.length vk ≤ f := by
              have := valueFuelAt_arrayLoop i.base.ep.length vk
              omega
            have hcnt' : (pushWord s (packedWord TAG_OPEN_ARRAY vp (vp + 1))).1.count ≤ vk := by
              rw [pushWord_count_of_room s _ hcap]; omega
            have hstep_push : ModelFull.Step s
                (pushWord s (packedWord TAG_OPEN_ARRAY vp (vp + 1))).1 :=
              pushWord_step_true (Prod.ext rfl h7)
            have hdoc2 : (pushWord s (packedWord TAG_OPEN_ARRAY vp (vp + 1))).1.doc = s.doc :=
              hstep_push.frame.1
            have hloop := IH.2.1 i
              (pushWord s (packedWord TAG_OPEN_ARRAY vp (vp + 1))).1
              (⟨i.base, vd + 1⟩ : ContainerInput) vk (ir - 1)
              (simInv_of_step hinv hstep_push) (bodyOracle_of_step hbody hstep_push)
              rfl hfuel' hdepth1 hir1 (by rw [hdoc2]; exact hout') hcnt'
            unfold ArrayLoopAgrees at hloop
            cases hres : arrayLoopFull f (⟨i.base, vd + 1⟩ : ContainerInput)
                (pushWord s (packedWord TAG_OPEN_ARRAY vp (vp + 1))).1 vk with
            | mk st' ks res =>
              rw [hres] at hloop
              first | dsimp only at hloop ⊢ | skip
              cases res with
              | ok =>
                obtain ⟨r, hri, hstep, htape, hcntr, hle, hexit⟩ := hloop
                rw [refBytes_eq_of_step hstep_push] at hri
                have hdne : ir ≠ 0 := by
                  intro h0
                  have hd0 : vd = Limits.default.maxDepth := by rw [hir] at h0; omega
                  have hge : vd ≥ i.base.depthLimit := by rw [hinv.depthLimit]; omega
                  exact h6 hge
                have hsucc_loop : ModelFull.epAt i.base vk =
                    skipFrom (refBytes i s) (vp + 1) := by
                  have h := staged_succ_of_delim hinv (k := vk - 1) (p := vp) hp.symm hpn hdelim
                  rwa [Nat.sub_add_cancel hk1] at h
                obtain ⟨r', hri', htok, hval, hnext⟩ :=
                  refArrayInside_done_congr hsucc_loop hri
                have hbrace := parseValue_bracket_eq (bs := refBytes i s) (i := vp) (depth := ir)
                  hlook hdne
                rw [hbrace, hri']
                refine ⟨{ tokens := Token.punct Punct.openBracket ⟨vp, vp + 1⟩ :: r'.tokens,
                          value := r'.value, next := r'.next,
                          consumed := by
                            have hc' := r'.consumed
                            have := skipFrom_ge (refBytes i s) (vp + 1)
                            omega },
                  rfl, ?_, ?_, ?_, ?_, ?_⟩
                · exact ModelFull.step_trans (pushWord_step_true (Prod.ext rfl h7)) hstep
                · rw [htape, (pushWord_tape_true (Prod.ext rfl h7)).1, htok]
                  simp [packedTokens, packedToken, List.append_assoc]
                · rw [hcntr, (pushWord_tape_true (Prod.ext rfl h7)).2, htok]
                  simp only [List.length_cons]
                  omega
                · exact hle
                · rw [hexit, ← hnext]
                  simp only [refBytes_eq_of_step (pushWord_step_true (Prod.ext rfl h7))]
              | invalid =>
                obtain ⟨e, he, hdiag⟩ := hloop
                rw [refBytes_eq_of_step hstep_push] at he
                have hdne : ir ≠ 0 := by
                  intro h0
                  have hd0 : vd = Limits.default.maxDepth := by rw [hir] at h0; omega
                  have hge : vd ≥ i.base.depthLimit := by rw [hinv.depthLimit]; omega
                  exact h6 hge
                have hsucc_loop : ModelFull.epAt i.base vk =
                    skipFrom (refBytes i s) (vp + 1) := by
                  have h := staged_succ_of_delim hinv (k := vk - 1) (p := vp) hp.symm hpn hdelim
                  rwa [Nat.sub_add_cancel hk1] at h
                have he' := refArrayInside_fail_congr hsucc_loop he
                have hbrace := parseValue_bracket_eq (bs := refBytes i s) (i := vp) (depth := ir)
                  hlook hdne
                rw [hbrace, he']
                first | dsimp only | skip
                exact Or.inl ⟨e, rfl, diagOK_doc hdoc2 hdiag⟩
              | limit =>
                obtain ⟨off, hoff, he⟩ := hloop
                rw [refBytes_eq_of_step hstep_push] at he
                have hdne : ir ≠ 0 := by
                  intro h0
                  have hd0 : vd = Limits.default.maxDepth := by rw [hir] at h0; omega
                  have hge : vd ≥ i.base.depthLimit := by rw [hinv.depthLimit]; omega
                  exact h6 hge
                have hsucc_loop : ModelFull.epAt i.base vk =
                    skipFrom (refBytes i s) (vp + 1) := by
                  have h := staged_succ_of_delim hinv (k := vk - 1) (p := vp) hp.symm hpn hdelim
                  rwa [Nat.sub_add_cancel hk1] at h
                have he' := refArrayInside_fail_congr hsucc_loop he
                have hbrace := parseValue_bracket_eq (bs := refBytes i s) (i := vp) (depth := ir)
                  hlook hdne
                rw [hbrace, he']
                first | dsimp only | skip
                exact ⟨off, hoff, rfl⟩
              | aborted => exact hloop
          · rw [if_neg h7]
            first | dsimp only | skip
            have hpush : (pushWord s (packedWord TAG_OPEN_ARRAY vp (vp + 1))).2 = true :=
              (pushWord_spec s _).1.mpr hcap
            exact absurd hpush h7
      · rw [if_neg h5]
        first | dsimp only | skip
        by_cases h8 : s.doc.getD vp 0 = 0x22
        · rw [if_pos h8]
          first | dsimp only | skip
          have hkq : vk - 1 < i.base.ep.length :=
            lt_epLen_of_epAt_lt (by rw [← hp]; exact hpn)
          have hkqn : ModelFull.epAt i.base (vk - 1) < i.base.n := by rw [← hp]; exact hpn
          have hquote : s.doc.getD (ModelFull.epAt i.base (vk - 1)) 0 = 0x22 := by
            rw [← hp]; exact h8
          have houtq : (alignCarry (docU8 s.doc i.base.n)
              (ModelFull.epAt i.base (vk - 1))).inside = false := by
            rw [← hp]; exact hout
          have hroom : s.count < s.capacity :=
            count_lt_capacity s hinv.nMax hinv.capMax hk1n (by omega)
          have hO7 := stringCore_parseValue_agrees (i := i) (s := s)
            (kq := vk - 1) (kexit := vk + 1) (ir := ir)
            hinv hbody hkq hkqn hquote houtq hroom
          simp only [Nat.sub_add_cancel hk1] at hO7
          rw [← hp] at hO7
          cases hmodel : stringCoreFull i.base vp (ModelFull.epAt i.base vk) (vk + 1) s with
          | mk st' ks res =>
            rw [hmodel] at hO7
            first | dsimp only at hO7 ⊢ | skip
            cases res with
            | ok =>
              obtain ⟨pv, hparse, htok, hnext, hks, hstep, htape, hcount'⟩ := hO7
              have hclose_lt : ModelFull.epAt i.base vk < i.base.n := by
                by_cases hc : ModelFull.epAt i.base vk < i.base.n
                · exact hc
                · exfalso
                  have hsc : stringCoreFull i.base vp (ModelFull.epAt i.base vk) (vk + 1) s =
                      invOut s (vk + 1) .unexpectedEnd vp := by
                    simp [stringCoreFull, hc]
                  rw [hsc] at hmodel
                  simp [invOut] at hmodel
              have hquoteAlign : IsQuoteB (alignByte (docU8 s.doc i.base.n) vp) = true := by
                rw [alignByte_eq_docU8_getD hinv hpn, h8]
                decide
              have hopen := staged_succ_of_quoteOpen hinv (k := vk - 1) (p := vp) hp.symm hpn
                hquoteAlign hout
              simp only [Nat.sub_add_cancel hk1] at hopen
              have hinside : (alignCarry (docU8 s.doc i.base.n)
                  (ModelFull.epAt i.base vk)).inside = true := by
                rcases hopen.2.2 with hh | hh
                · omega
                · exact hh.2.2
              have hqclose : IsQuoteB (alignByte (docU8 s.doc i.base.n)
                  (ModelFull.epAt i.base vk)) = true := by
                rcases hopen.2.2 with hh | hh
                · omega
                · exact hh.1
              have hclose := staged_succ_of_quoteClose hinv (k := vk)
                (p := ModelFull.epAt i.base vk) rfl hclose_lt hqclose hinside
              have hcountle : st'.count ≤ ks := by
                rw [hcount', htok, hks]
                simp
                omega
              refine ⟨pv, hparse, hstep, htape, hcount', hcountle, ?_⟩
              rw [hks, hnext, hclose]
            | invalid => exact Or.inl (by simpa using hO7)
            | limit => exact (by simpa using hO7)
            | aborted => exact (by simpa using hO7)
        · rw [if_neg h8]
          first | dsimp only | skip
          by_cases h9 : scalarStart (s.doc.getD vp 0) = true
          · rw [if_pos h9]
            first | dsimp only | skip
            by_cases hsc : s.count < s.capacity
            · rw [if_pos hsc]
              first | dsimp only | skip
              have hentry : docEntry (docU8 s.doc i.base.n) vp = true :=
                docEntry_of_epAt hinv hp.symm hpn
              have hal : alignByte (docU8 s.doc i.base.n) vp =
                  UInt8.ofNat (s.doc.getD vp 0) := alignByte_eq_docU8_getD hinv hpn
              have hbyte : s.doc.getD vp 0 < 256 := hinv.bytes vp hpn
              have hdocsc : docScalar (docU8 s.doc i.base.n) vp = true :=
                docScalar_of_scalarStart hal hbyte h9 hentry
              have hsucc : vip = skipFrom (refBytes i s)
                  (scalarRunEnd (docU8 s.doc i.base.n) vp) := by
                have h := staged_succ_of_scalar hinv (k := vk - 1) (p := vp) hp.symm hpn hdocsc
                rw [Nat.sub_add_cancel hk1] at h
                rw [hip]; exact h
              have hsl := scalarFull_parseValue_agrees (i := i) (s := s)
                (vi := (⟨i.base, vp, vd, vk, vip⟩ : ValueInput))
                (ir := ir) hinv hdepth hir hk1 hp hip hpn h9 hsucc rfl hcount hsc
              cases hres : scalarFull (⟨i.base, vp, vd, vk, vip⟩ : ValueInput) s with
              | mk st' ks res =>
                rw [hres] at hsl
                first | dsimp only at hsl ⊢ | skip
                cases res with
                | ok =>
                  obtain ⟨pv, hparse, hstep, htape, hcount', hexit⟩ := hsl
                  refine ⟨pv, hparse, hstep, htape, hcount', ?_, hexit⟩
                  have hroomle : st'.count ≤ ks := by
                    have h := (scalarFull_room (⟨i.base, vp, vd, vk, vip⟩ : ValueInput) s
                      hcount hsc).okCount (by rw [hres])
                    simpa [hres] using h
                  exact hroomle
                | invalid => simpa using hsl
                | limit => simpa using hsl
                | aborted => simpa using hsl
            · rw [if_neg hsc]
              first | dsimp only | skip
              exact absurd hcap hsc
          · rw [if_neg h9]
            first | dsimp only | skip
            have hb : (refBytes i s)[vp]? = some (UInt8.ofNat (s.doc.getD vp 0)) :=
              refBytes_getElem?_of_doc hinv hpn (hinv.bytes vp hpn) rfl
            have h9f : scalarStart (s.doc.getD vp 0) = false := by
              cases h : scalarStart (s.doc.getD vp 0) with
              | false => rfl
              | true => exact absurd h h9
            have hnot := scalarStart_false_num (hinv.bytes vp hpn) h9f
            obtain ⟨hlit1, hlit2, hlit3⟩ := scalarStart_false_lit (hinv.bytes vp hpn) h9f
            have hc5 : UInt8.ofNat (s.doc.getD vp 0) ≠ 0x5B :=
              ofNat_ne_of_ne (hinv.bytes vp hpn) (by decide) (by omega)
            have hc7 : UInt8.ofNat (s.doc.getD vp 0) ≠ 0x7B :=
              ofNat_ne_of_ne (hinv.bytes vp hpn) (by decide) (by omega)
            have hc2 : UInt8.ofNat (s.doc.getD vp 0) ≠ 0x22 :=
              ofNat_ne_of_ne (hinv.bytes vp hpn) (by decide) (by omega)
            refine Or.inl ⟨_, parseValue_unexpected_eq hb hnot
              ⟨hc5, hc7, hc2, hlit1, hlit2, hlit3⟩, ?_⟩
            intro _ _
            simp [DiagOK, pinErrorFull]

/-! ## Support: delimiter and scalar byte facts -/

theorem isDelimB_false_facts {b : UInt8} (h : IsDelimB b = false) :
    b ≠ 0x2C ∧ b ≠ 0x3A ∧ b ≠ 0x7B ∧ b ≠ 0x7D ∧ b ≠ 0x5B ∧ b ≠ 0x5D := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hh
     have ht : IsDelimB b = true := by rw [hh]; decide
     rw [ht] at h
     exact Bool.noConfusion h)

theorem refBytes_scalar_facts {i : EntryInput} {s : PhaseState} (h : SimInv i s)
    {raw : Nat} (hraw : raw < i.base.n)
    (hsc : docScalar (docU8 s.doc i.base.n) raw = true) :
    ∃ c : UInt8, (refBytes i s)[raw]? = some c ∧ IsSpaceB c = false ∧
      c ≠ 0x2C ∧ c ≠ 0x5D ∧ c ≠ 0x7D := by
  have hal : alignByte (docU8 s.doc i.base.n) raw = UInt8.ofNat (s.doc.getD raw 0) :=
    alignByte_eq_docU8_getD h hraw
  obtain ⟨-, hdel, -, hsp⟩ := docScalar_true_components hsc
  have halign : alignByte (docU8 s.doc i.base.n) raw =
      (padded (docU8 s.doc i.base.n))[raw]?.getD 0 := by
    rw [alignByte, List.getD_eq_getElem?_getD]
  rw [← halign, hal] at hdel hsp
  obtain ⟨h2c, -, -, h7d, -, h5d⟩ := isDelimB_false_facts hdel
  exact ⟨_, refBytes_getElem?_of_doc h hraw (h.bytes raw hraw) rfl, hsp, h2c, h5d, h7d⟩

/-! ## The array loop frame -/

theorem arrayLoop_succ (f : Nat) (IH : SimAll f) :
    ∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      arrayLoopFuelAt i.base.ep.length k ≤ f + 1 →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
      s.count ≤ k →
      ArrayLoopAgrees i s (f + 1) ci k ir := by
  intro i s ci k ir hinv hbody hbase hfuel hdepth hir hout hcount
  obtain ⟨cb, cd⟩ := ci
  simp only at hbase
  subst hbase
  first | dsimp only at hdepth hir | skip
  unfold ArrayLoopAgrees
  simp only [arrayLoopFull]
  by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
  · rw [if_pos h1]
    first | dsimp only | skip
    have hpn : ModelFull.epAt i.base k = i.base.n := by
      have := epAt_le_n hinv.spec k; omega
    have hnone : (refBytes i s)[ModelFull.epAt i.base k]? = none :=
      refBytes_getElem?_none hinv (by omega)
    have hnot : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = false := by
      rw [byteAtB_eq_false_iff, hnone]; simp
    refine ⟨.unexpectedEnd (ModelFull.epAt i.base k), ?_, ?_⟩
    · unfold refArrayInside
      rw [if_neg (by rw [hnot]; simp)]
      rw [parseValue_none hnone]
    · intro _ he
      exact absurd he (by simp [ExactRowClass])
  · rw [if_neg h1]
    first | dsimp only | skip
    have hpn : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
    have hkL : k < i.base.ep.length := lt_epLen_of_epAt_lt hpn
    have hcap : s.count < s.capacity :=
      count_lt_capacity s hinv.nMax hinv.capMax (epAt_lt_index hinv.spec rfl hpn) hcount
    by_cases h2 : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x5D
    · rw [if_pos h2]
      first | dsimp only | skip
      have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = true :=
        (byteAtB_refBytes hinv hpn (by decide)).mpr h2
      have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)) = true := by
        rw [alignByte_eq_docU8_getD hinv hpn, h2]
        decide
      by_cases hpush : (pushWord s (packedWord TAG_CLOSE_ARRAY (ModelFull.epAt i.base k)
          (ModelFull.epAt i.base k + 1))).2 = true
      · rw [if_pos hpush]
        first | dsimp only | skip
        refine ⟨{ tokens := [Token.punct Punct.closeBracket ⟨ModelFull.epAt i.base k,
                          ModelFull.epAt i.base k + 1⟩],
                  value := .array [], next := ModelFull.epAt i.base k + 1,
                  consumed := by omega },
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold refArrayInside
          rw [if_pos hByte]
          first | rfl | skip
        · exact pushWord_step_true (Prod.ext rfl hpush)
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).1]
          simp [packedTokens, packedToken]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          simp only [List.length_cons, List.length_nil]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          omega
        · have hsucc := staged_succ_of_delim hinv (k := k) (p := ModelFull.epAt i.base k) rfl hpn hdelim
          rw [hsucc]
      · rw [if_neg hpush]
        first | dsimp only | skip
        have hpush' : (pushWord s (packedWord TAG_CLOSE_ARRAY (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).2 = true := (pushWord_spec s _).1.mpr hcap
        exact absurd hpush' hpush
    · rw [if_neg h2]
      first | dsimp only | skip
      have hfuelv : valueFuelAt i.base.ep.length (k + 1) ≤ f := by
        have := arrayLoopFuelAt_value i.base.ep.length k hkL
        omega
      have hv := IH.1 i s (⟨i.base, ModelFull.epAt i.base k, cd, k + 1,
          ModelFull.epAt i.base (k + 1)⟩ : ValueInput) ir
        hinv hbody rfl hfuelv hdepth hir (by dsimp only; omega) (by simp) rfl hout
        (by dsimp only; omega)
      unfold ValueAgrees at hv
      cases hrv : valueAtFull f (⟨i.base, ModelFull.epAt i.base k, cd, k + 1,
          ModelFull.epAt i.base (k + 1)⟩ : ValueInput) s with
      | mk st' ks res =>
        rw [hrv] at hv
        first | dsimp only at hv ⊢ | skip
        cases res with
        | ok =>
          obtain ⟨pv, hparse, hstep, htape, hcnt, hle, hexit⟩ := hv
          have hkge : k + 1 ≤ ks := by
            have := valueAt_k_ge f (⟨i.base, ModelFull.epAt i.base k, cd, k + 1,
              ModelFull.epAt i.base (k + 1)⟩ : ValueInput) s
            rw [hrv] at this
            simpa using this
          have hfuela : arrayAfterFuelAt i.base.ep.length ks ≤ f := by
            have := arrayLoopFuelAt_after i.base.ep.length k ks hkL hkge
            omega
          have hstep' : ModelFull.Step s st' := hstep
          have hinv' : SimInv i st' := simInv_of_step hinv hstep'
          have hbody' : BodyOracle i st' := bodyOracle_of_step hbody hstep'
          have hexit' : ModelFull.epAt i.base ks =
              skipFrom (refBytes i st') pv.next := by
            rw [refBytes_eq_of_step hstep']
            exact hexit
          have ha := IH.2.2.2.1 i st' (⟨i.base, cd⟩ : ContainerInput) ks pv.next ir
            hinv' hbody' rfl hfuela hdepth hir hexit' hle
          unfold ArrayAfterAgrees at ha
          cases hra : arrayAfterFull f (⟨i.base, cd⟩ : ContainerInput) st' ks with
          | mk st'' ks' res' =>
            rw [hra] at ha
            first | dsimp only at ha ⊢ | skip
            cases res' with
            | ok =>
              obtain ⟨r, hri, hstep2, htape2, hcnt2, hle2, hexit2⟩ := ha
              have hri' : refElemsAfter (refBytes i s) pv.next ir = .done r := by
                rw [← hri, refBytes_eq_of_step hstep']
              have hnone : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = false :=
                byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
              refine ⟨{ tokens := pv.tokens ++ r.tokens,
                        value := .array (pv.value :: r.values), next := r.next,
                        consumed := by
                          have := pv.consumed
                          have := r.moved
                          omega },
                ?_, ?_, ?_, ?_, ?_, ?_⟩
              · unfold refArrayInside
                rw [if_neg (by rw [hnone]; simp)]
                simp only [hparse, hri']
              · exact ModelFull.step_trans hstep hstep2
              · rw [htape2, htape, packedTokens_append, List.append_assoc]
              · rw [hcnt2, hcnt, List.length_append]
                omega
              · exact hle2
              · rw [hexit2]
                simp only [refBytes_eq_of_step hstep']
            | invalid =>
              obtain ⟨e, he, hdiag⟩ := ha
              have hri' : refElemsAfter (refBytes i s) pv.next ir = .fail (.invalid e) := by
                rw [← he, refBytes_eq_of_step hstep']
              have hnone : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = false :=
                byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
              refine ⟨e, ?_, diagOK_doc hstep'.frame.1 hdiag⟩
              unfold refArrayInside
              rw [if_neg (by rw [hnone]; simp)]
              simp only [hparse, hri']
            | limit =>
              obtain ⟨off, hoff, he⟩ := ha
              have hri' : refElemsAfter (refBytes i s) pv.next ir = .fail .depthExceeded := by
                rw [← he, refBytes_eq_of_step hstep']
              have hnone : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = false :=
                byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
              refine ⟨off, hoff, ?_⟩
              unfold refArrayInside
              rw [if_neg (by rw [hnone]; simp)]
              simp only [hparse, hri']
            | aborted => exact ha
        | invalid =>
          -- model returns the value result
          rcases hv with ⟨e, he, hdiag⟩ | ⟨pv, hparse, hnext, htend, hscp, hstartp, hsc⟩
          · have hnone : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = false :=
              byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
            refine ⟨e, ?_, hdiag⟩
            unfold refArrayInside
            rw [if_neg (by rw [hnone]; simp)]
            rw [he]
          · have hraw : pv.next < i.base.n := by
              have := epAt_le_n hinv.spec (k + 1)
              omega
            obtain ⟨c, hcget, hcsp, hc2, hc5, hc7⟩ := refBytes_scalar_facts hinv hraw hsc
            have he := refElemsAfter_fail_of_scalar (bs := refBytes i s) (raw := pv.next)
              (ir := ir) hcget hcsp hc2 hc5
            have hnone : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = false :=
              byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
            refine ⟨.expectedCloseBracket (skipFrom (refBytes i s) pv.next), ?_, ?_⟩
            · unfold refArrayInside
              rw [if_neg (by rw [hnone]; simp)]
              simp only [hparse, he]
            · intro _ hex
              exact absurd hex (by simp [ExactRowClass])
        | limit =>
          obtain ⟨off, hoff, he⟩ := hv
          have hnone : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = false :=
            byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
          refine ⟨off, hoff, ?_⟩
          unfold refArrayInside
          rw [if_neg (by rw [hnone]; simp)]
          rw [he]
        | aborted => exact hv

/-! ## The object loop frame -/

theorem objectLoop_succ (f : Nat) (IH : SimAll f) :
    ∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      objectLoopFuelAt i.base.ep.length k ≤ f + 1 →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
      s.count ≤ k →
      ObjectLoopAgrees i s (f + 1) ci k ir := by
  intro i s ci k ir hinv hbody hbase hfuel hdepth hir hout hcount
  obtain ⟨cb, cd⟩ := ci
  simp only at hbase
  subst hbase
  first | dsimp only at hdepth hir | skip
  unfold ObjectLoopAgrees
  simp only [objectLoopFull]
  by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
  · rw [if_pos h1]
    have hpn : ModelFull.epAt i.base k = i.base.n := by
      have := epAt_le_n hinv.spec k; omega
    have hnone : (refBytes i s)[ModelFull.epAt i.base k]? = none :=
      refBytes_getElem?_none hinv (by omega)
    have hnot : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x7D = false := by
      rw [byteAtB_eq_false_iff, hnone]; simp
    refine ⟨.unexpectedByte (ModelFull.epAt i.base k) 0, ?_, ?_⟩
    · unfold refObjectInside
      rw [if_neg (by rw [hnot]; simp)]
      unfold refObjectMember
      rw [parseKey_of_none hnone]
    · intro _ _
      simp [DiagOK, pinErrorFull]
  · rw [if_neg h1]
    have hpn : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
    have hkL : k < i.base.ep.length := lt_epLen_of_epAt_lt hpn
    have hcap : s.count < s.capacity :=
      count_lt_capacity s hinv.nMax hinv.capMax (epAt_lt_index hinv.spec rfl hpn) hcount
    by_cases h2 : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x7D
    · rw [if_pos h2]
      first | dsimp only | skip
      have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x7D = true :=
        (byteAtB_refBytes hinv hpn (by decide)).mpr h2
      have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)) = true := by
        rw [alignByte_eq_docU8_getD hinv hpn, h2]
        decide
      by_cases hpush : (pushWord s (packedWord TAG_CLOSE_OBJECT (ModelFull.epAt i.base k)
          (ModelFull.epAt i.base k + 1))).2 = true
      · rw [if_pos hpush]
        first | dsimp only | skip
        refine ⟨{ tokens := [Token.punct Punct.closeBrace ⟨ModelFull.epAt i.base k,
                          ModelFull.epAt i.base k + 1⟩],
                  value := .object [], next := ModelFull.epAt i.base k + 1,
                  consumed := by omega },
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold refObjectInside
          rw [if_pos hByte]
        · exact pushWord_step_true (Prod.ext rfl hpush)
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).1]
          simp [packedTokens, packedToken]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          simp only [List.length_cons, List.length_nil]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          omega
        · have hsucc := staged_succ_of_delim hinv (k := k) (p := ModelFull.epAt i.base k) rfl hpn hdelim
          rw [hsucc]
      · rw [if_neg hpush]
        first | dsimp only | skip
        have hpush' : (pushWord s (packedWord TAG_CLOSE_OBJECT (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).2 = true := (pushWord_spec s _).1.mpr hcap
        exact absurd hpush' hpush
    · rw [if_neg h2]
      first | dsimp only | skip
      by_cases h3 : s.doc.getD (ModelFull.epAt i.base k) 0 ≠ 0x22
      · rw [if_pos h3]
        first | dsimp only | skip
        have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x7D = false :=
          byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
        have hlook : (refBytes i s)[ModelFull.epAt i.base k]? =
            some (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0)) :=
          refBytes_getElem?_of_doc hinv hpn (hinv.bytes _ hpn) rfl
        refine ⟨.unexpectedByte (ModelFull.epAt i.base k)
          (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0)), ?_, ?_⟩
        · unfold refObjectInside
          rw [if_neg (by rw [hByte]; simp)]
          unfold refObjectMember
          rw [parseKey_of_not_quote hlook
            (ofNat_ne_of_ne (hinv.bytes _ hpn) (by decide) h3)]
          first | dsimp only | skip
        · intro _ _
          simp [DiagOK, pinErrorFull]
      · rw [if_neg h3]
        first | dsimp only | skip
        have hbyte : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x22 :=
          Classical.byContradiction (fun hh => h3 hh)
        have hkey := IH.2.2.2.2.2 i s (⟨i.base, cd⟩ : ContainerInput) (k + 1)
          (ModelFull.epAt i.base k) ir
          hinv hbody rfl (by
            have := objectLoopFuelAt_key i.base.ep.length k hkL
            omega) hdepth hir (by omega) (by simp) hpn hbyte hout (by omega)
        unfold ObjectKeyAgrees at hkey
        cases hres : objectKeyFull f { base := i.base, depth := cd } s (k + 1)
            (ModelFull.epAt i.base k) with
        | mk st' ks res =>
          rw [hres] at hkey
          first | dsimp only at hkey ⊢ | skip
          cases res with
          | ok =>
            obtain ⟨r, hri, hstep, htape, hcnt, hle, hexit⟩ := hkey
            have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x7D = false :=
              byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl (by
                intro hh; rw [hh] at h2; exact h2 rfl)
            refine ⟨{ tokens := r.tokens, value := .object r.members, next := r.next,
                      consumed := r.consumed },
              ?_, hstep, htape, hcnt, hle, ?_⟩
            · unfold refObjectInside
              rw [if_neg (by rw [hByte]; simp)]
              rw [hri]
            · rw [hexit]
          | invalid =>
            obtain ⟨e, he, hdiag⟩ := hkey
            have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x7D = false :=
              byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl (by
                intro hh; rw [hh] at h2; exact h2 rfl)
            refine ⟨e, ?_, hdiag⟩
            unfold refObjectInside
            rw [if_neg (by rw [hByte]; simp)]
            rw [he]
          | limit =>
            obtain ⟨off, hoff, he⟩ := hkey
            have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x7D = false :=
              byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl (by
                intro hh; rw [hh] at h2; exact h2 rfl)
            refine ⟨off, hoff, ?_⟩
            unfold refObjectInside
            rw [if_neg (by rw [hByte]; simp)]
            rw [he]
          | aborted => exact hkey

/-! ## The array after-value frame -/

/-! ## The array after-value frame -/

theorem arrayAfter_succ (f : Nat) (IH : SimAll f) :
    ∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k raw ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      arrayAfterFuelAt i.base.ep.length k ≤ f + 1 →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      ModelFull.epAt i.base k = skipFrom (refBytes i s) raw →
      s.count ≤ k →
      ArrayAfterAgrees i s (f + 1) ci k raw ir := by
  intro i s ci k raw ir hinv hbody hbase hfuel hdepth hir hep hcount
  obtain ⟨cb, cd⟩ := ci
  simp only at hbase
  subst hbase
  first | dsimp only at hdepth hir | skip
  unfold ArrayAfterAgrees
  simp only [arrayAfterFull]
  have hsk : skipFrom (refBytes i s) raw = ModelFull.epAt i.base k := hep.symm
  by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
  · rw [if_pos h1]
    first | dsimp only | skip
    have hpn : ModelFull.epAt i.base k = i.base.n := by
      have := epAt_le_n hinv.spec k; omega
    have hnone : (refBytes i s)[skipFrom (refBytes i s) raw]? = none := by
      rw [hsk, hpn]
      exact refBytes_getElem?_none hinv (Nat.le_refl _)
    have hclose : ByteAtB (refBytes i s) (skipFrom (refBytes i s) raw) 0x5D = false := by
      rw [byteAtB_eq_false_iff, hsk, hpn,
        refBytes_getElem?_none hinv (Nat.le_refl _)]
      simp
    have htail := parseElemsTail_of_none (bs := refBytes i s) (raw := raw) (ir := ir) hnone
    refine ⟨.expectedCloseBracket (skipFrom (refBytes i s) raw), ?_, ?_⟩
    · unfold refElemsAfter
      rw [htail]
      dsimp only
      rw [if_neg (by rw [hclose]; simp)]
    · intro _ hex
      exact absurd hex (by simp [ExactRowClass])
  · rw [if_neg h1]
    first | dsimp only | skip
    have hpn : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
    have hkL : k < i.base.ep.length := lt_epLen_of_epAt_lt hpn
    have hcap : s.count < s.capacity :=
      count_lt_capacity s hinv.nMax hinv.capMax (epAt_lt_index hinv.spec rfl hpn) hcount
    by_cases h2 : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x5D
    · rw [if_pos h2]
      first | dsimp only | skip
      have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x5D = true :=
        (byteAtB_refBytes hinv hpn (by decide)).mpr h2
      have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)) = true := by
        rw [alignByte_eq_docU8_getD hinv hpn, h2]
        decide
      by_cases hpush : (pushWord s (packedWord TAG_CLOSE_ARRAY (ModelFull.epAt i.base k)
          (ModelFull.epAt i.base k + 1))).2 = true
      · rw [if_pos hpush]
        first | dsimp only | skip
        have hlook : (refBytes i s)[ModelFull.epAt i.base k]? =
            some (UInt8.ofNat 0x5D) :=
          refBytes_getElem?_of_doc hinv hpn (by decide) h2
        have hlook' : (refBytes i s)[skipFrom (refBytes i s) raw]? =
            some (UInt8.ofNat 0x5D) := by
          rw [hsk]; exact hlook
        have htail := parseElemsTail_of_not_comma (bs := refBytes i s) (raw := raw)
          (ir := ir) hlook' (by decide)
        refine ⟨{ tokens := [Token.punct Punct.closeBracket ⟨skipFrom (refBytes i s) raw,
                          skipFrom (refBytes i s) raw + 1⟩],
                  values := [], next := skipFrom (refBytes i s) raw + 1,
                  moved := by
                    have := skipFrom_ge (refBytes i s) raw
                    omega },
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold refElemsAfter
          rw [htail]
          dsimp only
          rw [if_pos (by
            rw [byteAtB_eq_true_iff]
            exact hlook')]
          rfl
        · exact pushWord_step_true (Prod.ext rfl hpush)
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).1]
          simp [packedTokens, packedToken]
          rw [hsk]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          simp only [List.length_cons, List.length_nil]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          omega
        · have hsucc := staged_succ_of_delim hinv (k := k) (p := ModelFull.epAt i.base k)
            rfl hpn hdelim
          have hm : ModelFull.epAt i.base (k + 1) =
              skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1) := by
            rw [hsucc, ← hsk]
          exact hm
      · rw [if_neg hpush]
        first | dsimp only | skip
        have hpush' : (pushWord s (packedWord TAG_CLOSE_ARRAY (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).2 = true := (pushWord_spec s _).1.mpr hcap
        exact absurd hpush' hpush
    · rw [if_neg h2]
      first | dsimp only | skip
      by_cases h3 : s.doc.getD (ModelFull.epAt i.base k) 0 ≠ 0x2C
      · rw [if_pos h3]
        first | dsimp only | skip
        have hlook : (refBytes i s)[ModelFull.epAt i.base k]? =
            some (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0)) :=
          refBytes_getElem?_of_doc hinv hpn (hinv.bytes _ hpn) rfl
        have hlook' : (refBytes i s)[skipFrom (refBytes i s) raw]? =
            some (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0)) := by
          rw [hsk]; exact hlook
        have hne : UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0) ≠ 0x2C :=
          ofNat_ne_of_ne (hinv.bytes _ hpn) (by decide) h3
        have htail := parseElemsTail_of_not_comma (bs := refBytes i s) (raw := raw)
          (ir := ir) hlook' hne
        have hclose : ByteAtB (refBytes i s) (skipFrom (refBytes i s) raw) 0x5D = false := by
          have h := byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
          rwa [← hsk] at h
        refine ⟨.expectedCloseBracket (skipFrom (refBytes i s) raw), ?_, ?_⟩
        · unfold refElemsAfter
          rw [htail]
          dsimp only
          rw [if_neg (by rw [hclose]; simp)]
        · intro _ hex
          exact absurd hex (by simp [ExactRowClass])
      · rw [if_neg h3]
        first | dsimp only | skip
        have hcomm : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x2C :=
          Classical.byContradiction (fun hh => h3 hh)
        have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n)
            (ModelFull.epAt i.base k)) = true := by
          rw [alignByte_eq_docU8_getD hinv hpn, hcomm]
          decide
        have hlook : (refBytes i s)[ModelFull.epAt i.base k]? = some (UInt8.ofNat 0x2C) :=
          refBytes_getElem?_of_doc hinv hpn (by decide) hcomm
        have hlook' : (refBytes i s)[skipFrom (refBytes i s) raw]? =
            some (UInt8.ofNat 0x2C) := by
          rw [hsk]; exact hlook
        have houtv : (alignCarry (docU8 s.doc i.base.n)
            (ModelFull.epAt i.base (k + 1))).inside = false :=
          alignCarry_outside_of_epAt_delim hinv rfl hpn hdelim
        have hsuccv : ModelFull.epAt i.base (k + 1) =
            skipFrom (refBytes i s) (ModelFull.epAt i.base k + 1) :=
          staged_succ_of_delim hinv (k := k) (p := ModelFull.epAt i.base k) rfl hpn hdelim
        have hm : ModelFull.epAt i.base (k + 1) =
            skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1) := by
          rw [hsuccv, ← hsk]
        have hfuelv : valueFuelAt i.base.ep.length (k + 2) ≤ f := by
          have := arrayAfterFuelAt_value i.base.ep.length k hkL
          omega
        by_cases hpush : (pushWord s (packedWord TAG_COMMA (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).2 = true
        · rw [if_pos hpush]
          first | dsimp only | skip
          let s2 := (pushWord s (packedWord TAG_COMMA (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).1
          let vi : ValueInput :=
            ⟨i.base, skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1), cd,
              k + 2, ModelFull.epAt i.base (k + 2)⟩
          have hstep_push : ModelFull.Step s s2 :=
            pushWord_step_true (Prod.ext rfl hpush)
          have hdoc2 : s2.doc = s.doc := hstep_push.frame.1
          have hcnt2 : s2.count = s.count + 1 := pushWord_count_of_room s _ hcap
          have houtc : (alignCarry (docU8 s2.doc i.base.n) vi.p).inside = false := by
            rw [hdoc2]
            dsimp only [vi]
            rw [← hm]
            exact houtv
          rw [hm]
          have hv := IH.1 i s2 vi ir
            (simInv_of_step hinv hstep_push) (bodyOracle_of_step hbody hstep_push)
            rfl hfuelv hdepth hir (by dsimp only [vi]; omega) hm.symm rfl houtc
            (by rw [hcnt2]; dsimp only [vi]; omega)
          unfold ValueAgrees at hv
          cases hrv : valueAtFull f vi s2 with
          | mk st' ks res =>
            rw [hrv] at hv
            first | dsimp only at hv ⊢ | skip
            cases res with
            | ok =>
              obtain ⟨pv, hparse, hstep, htape, hcnt, hle, hexit⟩ := hv
              have hparse_s : parseValue (refBytes i s) (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) ir = .done pv := by
                simpa only [refBytes_eq_of_step hstep_push, vi] using hparse
              have hkge : k + 2 ≤ ks := by
                have := valueAt_k_ge f vi s2
                rw [hrv] at this
                simpa using this
              have hfuela : arrayAfterFuelAt i.base.ep.length ks ≤ f := by
                have := arrayAfterFuelAt_after i.base.ep.length k ks hkL hkge
                omega
              have hstep' : ModelFull.Step s st' :=
                ModelFull.step_trans hstep_push hstep
              have hinv' : SimInv i st' := simInv_of_step hinv hstep'
              have hbody' : BodyOracle i st' := bodyOracle_of_step hbody hstep'
              have hexit' : ModelFull.epAt i.base ks =
                  skipFrom (refBytes i st') pv.next := by
                rw [refBytes_eq_of_step hstep]
                exact hexit
              have ha := IH.2.2.2.1 i st' (⟨i.base, cd⟩ : ContainerInput) ks pv.next ir
                hinv' hbody' rfl hfuela hdepth hir hexit' hle
              unfold ArrayAfterAgrees at ha
              cases hra : arrayAfterFull f (⟨i.base, cd⟩ : ContainerInput) st' ks with
              | mk st'' ks' res' =>
                rw [hra] at ha
                first | dsimp only at ha ⊢ | skip
                cases res' with
                | ok =>
                  obtain ⟨r, hri, hstep2, htape2, hcnt2', hle2, hexit2⟩ := ha
                  have hri' : refElemsAfter (refBytes i s) pv.next ir = .done r := by
                    rw [← refBytes_eq_of_step hstep']
                    exact hri
                  obtain ⟨t, ht, hclose_t, htokr, hvalr, hnextr⟩ :=
                    refElemsAfter_done_spec hri'
                  let r' : RefElemsAfter raw :=
                    { tokens := (Token.punct Punct.comma
                        ⟨ModelFull.epAt i.base k, ModelFull.epAt i.base k + 1⟩ ::
                          pv.tokens) ++ r.tokens,
                      values := pv.value :: r.values, next := r.next,
                      moved := by
                        have h1 := skipFrom_ge (refBytes i s) raw
                        have h2 := skipFrom_ge (refBytes i s)
                          (skipFrom (refBytes i s) raw + 1)
                        have h3 := pv.consumed
                        dsimp only [vi] at h3
                        have hraw : raw ≤ pv.next := by omega
                        exact Nat.le_trans hraw r.moved }
                  refine ⟨r', ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · unfold refElemsAfter
                    rw [parseElemsTail_comma hlook']
                    simp only [r', hlook', hparse_s, ht, hclose_t, if_pos, hsk, htokr,
                      hvalr, hnextr, List.append_assoc]
                  · exact ModelFull.step_trans hstep_push
                      (ModelFull.step_trans hstep hstep2)
                  · rw [htape2, htape, (pushWord_tape_true (Prod.ext rfl hpush)).1]
                    simp [r', packedTokens, packedToken, List.append_assoc]
                  · rw [hcnt2', hcnt, (pushWord_tape_true (Prod.ext rfl hpush)).2]
                    simp only [r', List.length_cons, List.length_append]
                    omega
                  · exact hle2
                  · rw [hexit2]
                    simp only [refBytes_eq_of_step hstep']
                    rfl
                | invalid =>
                  obtain ⟨e, he, hdiag⟩ := ha
                  have he' : refElemsAfter (refBytes i s) pv.next ir = .fail (.invalid e) := by
                    rw [← refBytes_eq_of_step hstep']
                    exact he
                  unfold refElemsAfter at he' ⊢
                  rw [parseElemsTail_comma hlook']
                  simp only [hparse_s]
                  cases ht : parseElemsTail (refBytes i s) pv.next ir with
                  | fail e' =>
                    rw [ht] at he'
                    injection he' with heq
                    subst heq
                    exact ⟨e, rfl, diagOK_doc hstep'.frame.1 hdiag⟩
                  | done t =>
                    rw [ht] at he'
                    dsimp only at he'
                    by_cases hc : ByteAtB (refBytes i s) t.next 0x5D = true
                    · rw [if_pos hc] at he'
                      cases he'
                    · rw [if_neg hc] at he'
                      refine ⟨.expectedCloseBracket t.next, ?_, ?_⟩
                      · simp only [ht, if_neg hc]
                      · intro _ hex
                        exact absurd hex (by simp [ExactRowClass])
                | limit =>
                  obtain ⟨off, hoff, he⟩ := ha
                  have he' : refElemsAfter (refBytes i s) pv.next ir = .fail .depthExceeded := by
                    rw [← refBytes_eq_of_step hstep']
                    exact he
                  have he'' := refElemsAfter_comma_limit hlook' hparse_s he'
                  exact ⟨off, hoff, he''⟩
                | aborted => exact ha
            | invalid =>
              rcases hv with ⟨e, he, hdiag⟩ | ⟨pv, hparse, hnext, htend, hscp, hstartp, hsc⟩
              · have he_s : parseValue (refBytes i s) (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) ir = .fail (.invalid e) := by
                  simpa only [refBytes_eq_of_step hstep_push, vi] using he
                refine ⟨e, ?_, diagOK_doc hdoc2 hdiag⟩
                unfold refElemsAfter
                rw [parseElemsTail_comma hlook']
                simp only [hlook', he_s]
              · have hparse_s : parseValue (refBytes i s) (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) ir = .done pv := by
                  simpa only [refBytes_eq_of_step hstep_push, vi] using hparse
                have hsc_s : docScalar (docU8 s.doc i.base.n) pv.next = true := by
                  rw [hdoc2] at hsc
                  exact hsc
                have hraw : pv.next < i.base.n := by
                  dsimp only [vi] at hnext
                  have := epAt_le_n hinv.spec (k + 2)
                  omega
                obtain ⟨c, hcget, hcsp, hc2, hc5, hc7⟩ :=
                  refBytes_scalar_facts hinv hraw hsc_s
                have hskip : skipFrom (refBytes i s) pv.next = pv.next :=
                  skipFrom_eq_self_of_not_space hcget hcsp
                have hlooknext : (refBytes i s)[skipFrom (refBytes i s) pv.next]? = some c := by
                  rw [hskip]; exact hcget
                have htail := parseElemsTail_of_not_comma (bs := refBytes i s)
                  (raw := pv.next) (ir := ir) hlooknext hc2
                have hclose : ByteAtB (refBytes i s) (skipFrom (refBytes i s) pv.next) 0x5D = false := by
                  rw [byteAtB_eq_false_iff, hskip]
                  intro hsome
                  exact hc5 (Option.some.inj (hcget.symm.trans hsome))
                refine ⟨.expectedCloseBracket (skipFrom (refBytes i s) pv.next), ?_, ?_⟩
                · unfold refElemsAfter
                  rw [parseElemsTail_comma hlook']
                  simp only [hlook', hparse_s, htail]
                  rw [if_neg (by rw [hclose]; simp)]
                · intro _ hex
                  exact absurd hex (by simp [ExactRowClass])
            | limit =>
              obtain ⟨off, hoff, he⟩ := hv
              refine ⟨off, hoff, ?_⟩
              unfold refElemsAfter
              rw [parseElemsTail_comma hlook']
              have he_s : parseValue (refBytes i s) (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) ir = .fail .depthExceeded := by
                simpa only [refBytes_eq_of_step hstep_push, vi] using he
              simp only [hlook', he_s]
            | aborted => exact hv
        · rw [if_neg hpush]
          first | dsimp only | skip
          have hpush' : (pushWord s (packedWord TAG_COMMA (ModelFull.epAt i.base k)
              (ModelFull.epAt i.base k + 1))).2 = true := (pushWord_spec s _).1.mpr hcap
          exact absurd hpush' hpush

/-- The `RefMembersAfter` a comma-head member tail produces from one parsed
member at the next key. -/
def refMembersAfterCommaRecord {bs : Bytes} {raw : Nat} {quote : Nat}
    (hquote : quote = skipFrom bs (skipFrom bs raw + 1))
    (r : RefMember quote) : RefMembersAfter raw :=
  { tokens := Token.punct Punct.comma ⟨skipFrom bs raw, skipFrom bs raw + 1⟩ :: r.tokens,
    members := r.members,
    next := r.next,
    moved := by
      have h1 := skipFrom_ge bs raw
      have h2 := skipFrom_ge bs (skipFrom bs raw + 1)
      have h3 := r.consumed
      omega }

/-- The member tail at a comma head is the comma followed by the reference
member parse at the next key.  This is the composition identity used by the
object after-value frame. -/
theorem refMembersAfter_comma_eq {bs : Bytes} {raw quote ir : Nat}
    (hcomma : bs[skipFrom bs raw]? = some 0x2C)
    (hquote : quote = skipFrom bs (skipFrom bs raw + 1)) :
    refMembersAfter bs raw ir =
      match refObjectMember bs quote ir with
      | .fail e => .fail e
      | .done r => .done (refMembersAfterCommaRecord hquote r) := by
  subst quote
  unfold refMembersAfter refObjectMember
  rw [parseMembersTail_comma hcomma]
  cases hk : parseKey bs (skipFrom bs (skipFrom bs raw + 1)) with
  | fail e => simp [hk]
  | done k =>
    cases hb : ByteAtB bs (skipFrom bs k.next) 0x3A with
    | false => simp [hk, hb]
    | true =>
      cases hpv : parseValue bs (skipFrom bs (skipFrom bs k.next + 1)) ir with
      | fail e => simp [hk, hb, hpv]
      | done pv =>
        cases ht : parseMembersTail bs pv.next ir with
        | fail e => simp [refMembersAfter, hk, hb, hpv, ht]
        | done t =>
          cases hc : ByteAtB bs t.next 0x7D with
          | false => simp [refMembersAfter, hk, hb, hpv, ht, hc]
          | true => simp [refMembersAfter, hk, hb, hpv, ht, hc, refMembersAfterCommaRecord,
              List.cons_append, List.append_assoc]

/-! ## The object after-value frame -/

theorem objectAfter_succ (f : Nat) (IH : SimAll f) :
    ∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k raw ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      objectAfterFuelAt i.base.ep.length k ≤ f + 1 →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      ModelFull.epAt i.base k = skipFrom (refBytes i s) raw →
      s.count ≤ k →
      ObjectAfterAgrees i s (f + 1) ci k raw ir := by
  intro i s ci k raw ir hinv hbody hbase hfuel hdepth hir hep hcount
  obtain ⟨cb, cd⟩ := ci
  simp only at hbase
  subst hbase
  first | dsimp only at hdepth hir | skip
  unfold ObjectAfterAgrees
  simp only [objectAfterFull]
  have hsk : skipFrom (refBytes i s) raw = ModelFull.epAt i.base k := hep.symm
  by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
  · rw [if_pos h1]
    first | dsimp only | skip
    have hpn : ModelFull.epAt i.base k = i.base.n := by
      have := epAt_le_n hinv.spec k; omega
    have hnone : (refBytes i s)[skipFrom (refBytes i s) raw]? = none := by
      rw [hsk, hpn]
      exact refBytes_getElem?_none hinv (Nat.le_refl _)
    have hclose : ByteAtB (refBytes i s) (skipFrom (refBytes i s) raw) 0x7D = false := by
      rw [byteAtB_eq_false_iff, hsk, hpn,
        refBytes_getElem?_none hinv (Nat.le_refl _)]
      simp
    have htail := parseMembersTail_of_none (bs := refBytes i s) (raw := raw) (ir := ir) hnone
    refine ⟨.expectedCloseBrace (skipFrom (refBytes i s) raw), ?_, ?_⟩
    · unfold refMembersAfter
      rw [htail]
      dsimp only
      rw [if_neg (by rw [hclose]; simp)]
    · intro _ hex
      exact absurd hex (by simp [ExactRowClass])
  · rw [if_neg h1]
    first | dsimp only | skip
    have hpn : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
    have hkL : k < i.base.ep.length := lt_epLen_of_epAt_lt hpn
    have hcap : s.count < s.capacity :=
      count_lt_capacity s hinv.nMax hinv.capMax (epAt_lt_index hinv.spec rfl hpn) hcount
    by_cases h2 : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x7D
    · rw [if_pos h2]
      first | dsimp only | skip
      have hByte : ByteAtB (refBytes i s) (ModelFull.epAt i.base k) 0x7D = true :=
        (byteAtB_refBytes hinv hpn (by decide)).mpr h2
      have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)) = true := by
        rw [alignByte_eq_docU8_getD hinv hpn, h2]
        decide
      by_cases hpush : (pushWord s (packedWord TAG_CLOSE_OBJECT (ModelFull.epAt i.base k)
          (ModelFull.epAt i.base k + 1))).2 = true
      · rw [if_pos hpush]
        first | dsimp only | skip
        have hlook : (refBytes i s)[ModelFull.epAt i.base k]? =
            some (UInt8.ofNat 0x7D) :=
          refBytes_getElem?_of_doc hinv hpn (by decide) h2
        have hlook' : (refBytes i s)[skipFrom (refBytes i s) raw]? =
            some (UInt8.ofNat 0x7D) := by
          rw [hsk]; exact hlook
        have htail := parseMembersTail_of_not_comma (bs := refBytes i s) (raw := raw)
          (ir := ir) hlook' (by decide)
        refine ⟨{ tokens := [Token.punct Punct.closeBrace ⟨skipFrom (refBytes i s) raw,
                          skipFrom (refBytes i s) raw + 1⟩],
                  members := [], next := skipFrom (refBytes i s) raw + 1,
                  moved := by
                    have := skipFrom_ge (refBytes i s) raw
                    omega },
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold refMembersAfter
          rw [htail]
          dsimp only
          rw [if_pos (by
            rw [byteAtB_eq_true_iff]
            exact hlook')]
          rfl
        · exact pushWord_step_true (Prod.ext rfl hpush)
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).1]
          simp [packedTokens, packedToken]
          rw [hsk]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          simp only [List.length_cons, List.length_nil]
        · rw [(pushWord_tape_true (Prod.ext rfl hpush)).2]
          omega
        · have hsucc := staged_succ_of_delim hinv (k := k) (p := ModelFull.epAt i.base k)
            rfl hpn hdelim
          have hm : ModelFull.epAt i.base (k + 1) =
              skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1) := by
            rw [hsucc, ← hsk]
          exact hm
      · rw [if_neg hpush]
        first | dsimp only | skip
        have hpush' : (pushWord s (packedWord TAG_CLOSE_OBJECT (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).2 = true := (pushWord_spec s _).1.mpr hcap
        exact absurd hpush' hpush
    · rw [if_neg h2]
      first | dsimp only | skip
      by_cases h3 : s.doc.getD (ModelFull.epAt i.base k) 0 ≠ 0x2C
      · rw [if_pos h3]
        first | dsimp only | skip
        have hlook : (refBytes i s)[ModelFull.epAt i.base k]? =
            some (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0)) :=
          refBytes_getElem?_of_doc hinv hpn (hinv.bytes _ hpn) rfl
        have hlook' : (refBytes i s)[skipFrom (refBytes i s) raw]? =
            some (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0)) := by
          rw [hsk]; exact hlook
        have hne : UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base k) 0) ≠ 0x2C :=
          ofNat_ne_of_ne (hinv.bytes _ hpn) (by decide) h3
        have htail := parseMembersTail_of_not_comma (bs := refBytes i s) (raw := raw)
          (ir := ir) hlook' hne
        have hclose : ByteAtB (refBytes i s) (skipFrom (refBytes i s) raw) 0x7D = false := by
          have h := byteAtB_refBytes_false hinv hpn (hinv.bytes _ hpn) (by decide) rfl h2
          rwa [← hsk] at h
        refine ⟨.expectedCloseBrace (skipFrom (refBytes i s) raw), ?_, ?_⟩
        · unfold refMembersAfter
          rw [htail]
          dsimp only
          rw [if_neg (by rw [hclose]; simp)]
        · intro _ hex
          exact absurd hex (by simp [ExactRowClass])
      · rw [if_neg h3]
        first | dsimp only | skip
        have hcomm : s.doc.getD (ModelFull.epAt i.base k) 0 = 0x2C :=
          Classical.byContradiction (fun hh => h3 hh)
        have hdelim : IsDelimB (alignByte (docU8 s.doc i.base.n)
            (ModelFull.epAt i.base k)) = true := by
          rw [alignByte_eq_docU8_getD hinv hpn, hcomm]
          decide
        have hlook : (refBytes i s)[ModelFull.epAt i.base k]? = some (UInt8.ofNat 0x2C) :=
          refBytes_getElem?_of_doc hinv hpn (by decide) hcomm
        have hlook' : (refBytes i s)[skipFrom (refBytes i s) raw]? =
            some (UInt8.ofNat 0x2C) := by
          rw [hsk]; exact hlook
        have hsuccv : ModelFull.epAt i.base (k + 1) =
            skipFrom (refBytes i s) (ModelFull.epAt i.base k + 1) :=
          staged_succ_of_delim hinv (k := k) (p := ModelFull.epAt i.base k) rfl hpn hdelim
        have hquot : ModelFull.epAt i.base (k + 1) =
            skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1) := by
          rw [hsuccv, ← hsk]
        have hfuelk : objectKeyFuelAt i.base.ep.length (k + 2) ≤ f := by
          have := objectAfterFuelAt_key i.base.ep.length k hkL
          omega
        by_cases hpush : (pushWord s (packedWord TAG_COMMA (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).2 = true
        · rw [if_pos hpush]
          first | dsimp only | skip
          let s2 := (pushWord s (packedWord TAG_COMMA (ModelFull.epAt i.base k)
            (ModelFull.epAt i.base k + 1))).1
          have hstep_push : ModelFull.Step s s2 :=
            pushWord_step_true (Prod.ext rfl hpush)
          have hdoc2 : s2.doc = s.doc := hstep_push.frame.1
          have hcnt2 : s2.count = s.count + 1 := pushWord_count_of_room s _ hcap
          by_cases hcond : i.base.n ≤ ModelFull.epAt i.base (k + 1) ∨
              s.doc.getD (ModelFull.epAt i.base (k + 1)) 0 ≠ 0x22
          · rw [if_pos hcond]
            first | dsimp only | skip
            by_cases hle0 : i.base.n ≤ ModelFull.epAt i.base (k + 1)
            · have hlookpk : (refBytes i s)[ModelFull.epAt i.base (k + 1)]? = none :=
                refBytes_getElem?_none hinv hle0
              have hlookc : (refBytes i s)[skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)]? = none := by
                rw [← hquot]
                exact hlookpk
              have hkeyfail : parseKey (refBytes i s)
                  (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) =
                  .fail (.invalid (.unexpectedByte
                    (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) 0)) :=
                parseKey_of_none hlookc
              refine ⟨.unexpectedByte
                (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) 0, ?_, ?_⟩
              · unfold refMembersAfter
                rw [parseMembersTail_comma hlook']
                simp only [hkeyfail]
              · intro _ _
                simp [DiagOK, pinErrorFull, hquot]
            · have hpkn : ModelFull.epAt i.base (k + 1) < i.base.n := Nat.lt_of_not_le hle0
              have hq0 : s.doc.getD (ModelFull.epAt i.base (k + 1)) 0 ≠ 0x22 := by
                rcases hcond with hh | hh
                · exact absurd hh hle0
                · exact hh
              have hlookpk : (refBytes i s)[ModelFull.epAt i.base (k + 1)]? =
                  some (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base (k + 1)) 0)) :=
                refBytes_getElem?_of_doc hinv hpkn (hinv.bytes _ hpkn) rfl
              have hlookc : (refBytes i s)[skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)]? =
                  some (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base (k + 1)) 0)) := by
                rw [← hquot]
                exact hlookpk
              have hne' : UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base (k + 1)) 0) ≠ 0x22 :=
                ofNat_ne_of_ne (hinv.bytes _ hpkn) (by decide) hq0
              have hkeyfail : parseKey (refBytes i s)
                  (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1)) =
                  .fail (.invalid (.unexpectedByte
                    (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1))
                    (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base (k + 1)) 0)))) :=
                parseKey_of_not_quote hlookc hne'
              refine ⟨.unexpectedByte
                (skipFrom (refBytes i s) (skipFrom (refBytes i s) raw + 1))
                (UInt8.ofNat (s.doc.getD (ModelFull.epAt i.base (k + 1)) 0)), ?_, ?_⟩
              · unfold refMembersAfter
                rw [parseMembersTail_comma hlook']
                simp only [hkeyfail]
              · intro _ _
                simp [DiagOK, pinErrorFull, hquot]
          · rw [if_neg hcond]
            first | dsimp only | skip
            have hle : ¬ i.base.n ≤ ModelFull.epAt i.base (k + 1) :=
              fun hh => hcond (Or.inl hh)
            have hq : s.doc.getD (ModelFull.epAt i.base (k + 1)) 0 = 0x22 :=
              Classical.byContradiction (fun hh => hcond (Or.inr hh))
            have hpkn : ModelFull.epAt i.base (k + 1) < i.base.n := Nat.lt_of_not_le hle
            have houtk : (alignCarry (docU8 s2.doc i.base.n)
                (ModelFull.epAt i.base (k + 1))).inside = false := by
              rw [hdoc2]
              exact alignCarry_outside_of_epAt_delim hinv rfl hpn hdelim
            have hck : s2.count < k + 2 := by rw [hcnt2]; omega
            have hq2 : s2.doc.getD (ModelFull.epAt i.base (k + 1)) 0 = 0x22 := by
              rw [hdoc2]; exact hq
            have hkey := IH.2.2.2.2.2 i s2 (⟨i.base, cd⟩ : ContainerInput) (k + 2)
              (ModelFull.epAt i.base (k + 1)) ir
              (simInv_of_step hinv hstep_push) (bodyOracle_of_step hbody hstep_push)
              rfl hfuelk hdepth hir (by omega) (by simp) hpkn hq2 houtk hck
            unfold ObjectKeyAgrees at hkey
            cases hres : objectKeyFull f (⟨i.base, cd⟩ : ContainerInput) s2 (k + 2)
                (ModelFull.epAt i.base (k + 1)) with
            | mk st' ks res =>
              rw [hres] at hkey
              first | dsimp only at hkey ⊢ | skip
              cases res with
              | ok =>
                obtain ⟨r, hri, hstep, htape, hcnt, hle', hexit⟩ := hkey
                have hri_s : refObjectMember (refBytes i s) (ModelFull.epAt i.base (k + 1))
                    ir = .done r := by
                  simpa only [refBytes_eq_of_step hstep_push] using hri
                refine ⟨refMembersAfterCommaRecord hquot r,
                  ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [refMembersAfter_comma_eq hlook' hquot]
                  simp only [hri_s]
                · exact ModelFull.step_trans hstep_push hstep
                · rw [htape, (pushWord_tape_true (Prod.ext rfl hpush)).1]
                  simp [refMembersAfterCommaRecord, packedTokens, packedToken,
                    List.append_assoc, hsk]
                · rw [hcnt, hcnt2]
                  simp [refMembersAfterCommaRecord]
                  omega
                · exact hle'
                · rw [hexit]
                  simp only [refBytes_eq_of_step hstep_push, refMembersAfterCommaRecord]
              | invalid =>
                obtain ⟨e, he, hdiag⟩ := hkey
                have he_s : refObjectMember (refBytes i s) (ModelFull.epAt i.base (k + 1))
                    ir = .fail (.invalid e) := by
                  simpa only [refBytes_eq_of_step hstep_push] using he
                refine ⟨e, ?_, diagOK_doc hdoc2 hdiag⟩
                rw [refMembersAfter_comma_eq hlook' hquot]
                simp only [he_s]
              | limit =>
                obtain ⟨off, hoff, he⟩ := hkey
                have he_s : refObjectMember (refBytes i s) (ModelFull.epAt i.base (k + 1))
                    ir = .fail .depthExceeded := by
                  simpa only [refBytes_eq_of_step hstep_push] using he
                refine ⟨off, hoff, ?_⟩
                rw [refMembersAfter_comma_eq hlook' hquot]
                simp only [he_s]
              | aborted => exact hkey
        · rw [if_neg hpush]
          first | dsimp only | skip
          have hpush' : (pushWord s (packedWord TAG_COMMA (ModelFull.epAt i.base k)
              (ModelFull.epAt i.base k + 1))).2 = true := (pushWord_spec s _).1.mpr hcap
          exact absurd hpush' hpush

/-- The reference value parse transports across an index equality. -/
theorem parseValue_done_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {pv : Parsed a} (hp : parseValue bs a ir = .done pv) :
    ∃ pv' : Parsed b, parseValue bs b ir = .done pv' ∧
      pv'.tokens = pv.tokens ∧ pv'.value = pv.value ∧ pv'.next = pv.next := by
  cases h
  exact ⟨pv, hp, rfl, rfl, rfl⟩

theorem parseValue_fail_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {e : ParseError} (hp : parseValue bs a ir = .fail e) :
    parseValue bs b ir = .fail e := by
  cases h
  exact hp

theorem refMembersAfter_done_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {r : RefMembersAfter a} (hr : refMembersAfter bs a ir = .done r) :
    ∃ r' : RefMembersAfter b, refMembersAfter bs b ir = .done r' ∧
      r'.tokens = r.tokens ∧ r'.members = r.members ∧ r'.next = r.next := by
  cases h
  exact ⟨r, hr, rfl, rfl, rfl⟩

theorem refMembersAfter_fail_congr {bs : Bytes} {a b ir : Nat} (h : a = b)
    {e : ParseError} (hr : refMembersAfter bs a ir = .fail e) :
    refMembersAfter bs b ir = .fail e := by
  cases h
  exact hr

/-! ## The object key frame -/

theorem objectKey_succ (f : Nat) (IH : SimAll f) :
    ∀ (i : EntryInput) (s : PhaseState) (ci : ContainerInput) (k quote ir : Nat),
      SimInv i s → BodyOracle i s → ci.base = i.base →
      objectKeyFuelAt i.base.ep.length k ≤ f + 1 →
      ci.depth ≤ Limits.default.maxDepth →
      ir = Limits.default.maxDepth - ci.depth →
      1 ≤ k →
      ModelFull.epAt i.base (k - 1) = quote →
      quote < i.base.n →
      s.doc.getD quote 0 = 0x22 →
      (alignCarry (docU8 s.doc i.base.n) quote).inside = false →
      s.count < k →
      ObjectKeyAgrees i s (f + 1) ci k quote ir := by
  intro i s ci k quote ir hinv hbody hbase hfuel hdepth hir hk1 hprev hqn hquote hout hcount
  obtain ⟨cb, cd⟩ := ci
  simp only at hbase
  subst hbase
  first | dsimp only at hdepth hir hk1 hprev hqn hquote hout hcount hfuel | skip
  unfold ObjectKeyAgrees
  simp only [objectKeyFull]
  have hkqlen : k - 1 < i.base.ep.length :=
    lt_epLen_of_epAt_lt (by rw [hprev]; exact hqn)
  have hcap : s.count < s.capacity := by
    refine count_lt_capacity s hinv.nMax hinv.capMax (k := k - 1) ?_ ?_
    · exact epAt_lt_index hinv.spec hprev hqn
    · omega
  by_cases h1 : i.base.n ≤ ModelFull.epAt i.base k
  · rw [if_pos h1]
    first | dsimp only | skip
    have hscof : ModelFull.stringCoreFull i.base quote (ModelFull.epAt i.base k) k s =
        invOut s k .unexpectedEnd quote := by
      simp [ModelFull.stringCoreFull, Nat.not_lt.mpr h1]
    have hO7 := stringCore_parseKey_agrees (i := i) (s := s) (kq := k - 1)
      (kexit := k) hinv hbody hkqlen (by rw [hprev]; exact hqn)
      (by rw [hprev]; exact hquote) (by rw [hprev]; exact hout) hcap
    simp only [Nat.sub_add_cancel hk1] at hO7
    rw [hprev] at hO7
    rw [hscof] at hO7
    obtain ⟨e, he, hdiag⟩ := by simpa [invOut] using hO7
    exact ⟨e, by unfold refObjectMember; rw [he], hdiag⟩
  · rw [if_neg h1]
    first | dsimp only | skip
    have hpn : ModelFull.epAt i.base k < i.base.n := Nat.lt_of_not_le h1
    have hkLk : k < i.base.ep.length := by
      rw [hinv.spec, entryArray_length]
      have := epAt_lt_index hinv.spec hprev hqn
      omega
    have hrbroom : RoomOut s
        (ModelFull.stringCoreFull i.base quote (ModelFull.epAt i.base k) k s) :=
      stringCore_room_lt i.base quote (ModelFull.epAt i.base k) k s hcount hcap
    have hO7 := stringCore_parseKey_agrees (i := i) (s := s) (kq := k - 1)
      (kexit := k) hinv hbody hkqlen (by rw [hprev]; exact hqn)
      (by rw [hprev]; exact hquote) (by rw [hprev]; exact hout) hcap
    simp only [Nat.sub_add_cancel hk1] at hO7
    rw [hprev] at hO7
    cases hmodel : ModelFull.stringCoreFull i.base quote (ModelFull.epAt i.base k) k s with
    | mk s1 ks1 res =>
      rw [hmodel] at hO7
      first | dsimp only at hO7 ⊢ | skip
      have hrbroom' : RoomOut s ⟨s1, ks1, res⟩ := by
        rwa [hmodel] at hrbroom
      cases res with
      | ok =>
        obtain ⟨kref, hpk, htok_s, hnext, hks, hstep_s, htape_s, hcnt_s⟩ := hO7
        have hqs : IsQuoteB (alignByte (docU8 s.doc i.base.n) quote) = true := by
          rw [alignByte_eq_docU8_getD hinv hqn, hquote]
          decide
        have hopen := staged_succ_of_quoteOpen hinv (k := k - 1) (p := quote)
          hprev hqn hqs hout
        simp only [Nat.sub_add_cancel hk1] at hopen
        have hqclose : IsQuoteB (alignByte (docU8 s.doc i.base.n)
            (ModelFull.epAt i.base k)) = true := by
          rcases hopen.2.2 with hh | hh
          · omega
          · exact hh.1
        have hinside : (alignCarry (docU8 s.doc i.base.n)
            (ModelFull.epAt i.base k)).inside = true := by
          rcases hopen.2.2 with hh | hh
          · omega
          · exact hh.2.2
        have hcp : ModelFull.epAt i.base (k + 1) =
            skipFrom (refBytes i s) (ModelFull.epAt i.base k + 1) :=
          staged_succ_of_quoteClose hinv (k := k) (p := ModelFull.epAt i.base k)
            rfl hpn hqclose hinside
        have hcp' : ModelFull.epAt i.base (k + 1) = skipFrom (refBytes i s) kref.next := by
          rw [hcp, hnext]
        have hs1cnt : s1.count ≤ k := by
          have h := hrbroom'.okCount (by rfl)
          rw [hks] at h
          exact h
        have hs1cap : s1.capacity = s.capacity := hrbroom'.cap
        have hs1doc : s1.doc = s.doc := hstep_s.frame.1
        by_cases hcolon : i.base.n ≤ ModelFull.epAt i.base (k + 1) ∨
            s.doc.getD (ModelFull.epAt i.base (k + 1)) 0 ≠ 0x3A
        · rw [if_pos hcolon]
          first | dsimp only | skip
          have hbytef : ByteAtB (refBytes i s) (skipFrom (refBytes i s) kref.next) 0x3A = false := by
            by_cases hle : i.base.n ≤ ModelFull.epAt i.base (k + 1)
            · have hnone : (refBytes i s)[skipFrom (refBytes i s) kref.next]? = none := by
                rw [← hcp']
                exact refBytes_getElem?_none hinv hle
              rw [byteAtB_eq_false_iff, hnone]
              simp
            · have hlt : ModelFull.epAt i.base (k + 1) < i.base.n := Nat.lt_of_not_le hle
              have hne : s.doc.getD (ModelFull.epAt i.base (k + 1)) 0 ≠ 0x3A := by
                rcases hcolon with hh | hh
                · exact absurd hh hle
                · exact hh
              have hb := byteAtB_refBytes_false hinv hlt (hinv.bytes _ hlt)
                (by decide) rfl hne
              rwa [← hcp']
          refine ⟨.expectedColon (skipFrom (refBytes i s) kref.next), ?_, ?_⟩
          · unfold refObjectMember
            rw [hpk]
            dsimp only
            rw [if_neg (by rw [hbytef]; simp)]
          · intro _ _
            simp [DiagOK, pinErrorFull, hcp']
        · rw [if_neg hcolon]
          first | dsimp only | skip
          have hle : ¬ i.base.n ≤ ModelFull.epAt i.base (k + 1) :=
            fun hh => hcolon (Or.inl hh)
          have hcomm : s.doc.getD (ModelFull.epAt i.base (k + 1)) 0 = 0x3A :=
            Classical.byContradiction (fun hh => hcolon (Or.inr hh))
          have hcplt : ModelFull.epAt i.base (k + 1) < i.base.n := Nat.lt_of_not_le hle
          have hcolon_byte : ByteAtB (refBytes i s)
              (skipFrom (refBytes i s) kref.next) 0x3A = true := by
            rw [← hcp']
            exact (byteAtB_refBytes hinv hcplt (by decide)).mpr hcomm
          have hcolon_delim : IsDelimB (alignByte (docU8 s.doc i.base.n)
              (ModelFull.epAt i.base (k + 1))) = true := by
            rw [alignByte_eq_docU8_getD hinv hcplt, hcomm]
            decide
          have hk1n : k + 1 < i.base.n := epAt_lt_of_lt hinv.spec hcplt
          by_cases hpush : (pushWord s1 (packedWord TAG_COLON (ModelFull.epAt i.base (k + 1))
              (ModelFull.epAt i.base (k + 1) + 1))).2 = true
          · rw [if_pos hpush]
            first | dsimp only | skip
            let s2 := (pushWord s1 (packedWord TAG_COLON (ModelFull.epAt i.base (k + 1))
              (ModelFull.epAt i.base (k + 1) + 1))).1
            have hstep_push : ModelFull.Step s1 s2 :=
              pushWord_step_true (Prod.ext rfl hpush)
            have hdoc2 : s2.doc = s1.doc := hstep_push.frame.1
            have hroom1 : s1.count < s1.capacity := (pushWord_spec s1 _).1.mp hpush
            have hcnt_push : s2.count = s1.count + 1 :=
              pushWord_count_of_room s1 _ hroom1
            have hsucc2 : ModelFull.epAt i.base (k + 2) =
                skipFrom (refBytes i s) (ModelFull.epAt i.base (k + 1) + 1) :=
              staged_succ_of_delim hinv (k := k + 1)
                (p := ModelFull.epAt i.base (k + 1)) rfl hcplt hcolon_delim
            let vi : ValueInput :=
              ⟨i.base, ModelFull.epAt i.base (k + 2), cd, k + 3,
                ModelFull.epAt i.base (k + 3)⟩
            have hvi : vi.p = skipFrom (refBytes i s) (skipFrom (refBytes i s) kref.next + 1) := by
              dsimp only [vi]
              rw [hsucc2, hcp']
            have hfuelv : valueFuelAt i.base.ep.length (k + 3) ≤ f := by
              have := objectKeyFuelAt_value i.base.ep.length k hkLk
              omega
            have houtv : (alignCarry (docU8 s2.doc i.base.n) vi.p).inside = false := by
              rw [hdoc2, hs1doc]
              dsimp only [vi]
              exact alignCarry_outside_of_epAt_delim hinv (k := k + 1)
                rfl hcplt hcolon_delim
            have hcntv : s2.count < k + 3 := by
              rw [hcnt_push]
              omega
            have hv := IH.1 i s2 vi ir
              (simInv_of_step (simInv_of_step hinv hstep_s) hstep_push)
              (bodyOracle_of_step (bodyOracle_of_step hbody hstep_s) hstep_push)
              rfl hfuelv hdepth hir (by dsimp only [vi]; omega)
              (by rfl) (by rfl) houtv hcntv
            unfold ValueAgrees at hv
            cases hrv : valueAtFull f vi s2 with
            | mk st' ks res =>
              rw [hrv] at hv
              first | dsimp only at hv ⊢ | skip
              cases res with
              | ok =>
                obtain ⟨pv, hparse, hstepv, htapev, hcntv', hlev, hexitv⟩ := hv
                have hkge : k + 3 ≤ ks := by
                  have := valueAt_k_ge f vi s2
                  rw [hrv] at this
                  simpa [vi] using this
                have hfuela : objectAfterFuelAt i.base.ep.length ks ≤ f := by
                  have := objectKeyFuelAt_after i.base.ep.length k ks hkLk (by omega)
                  omega
                have hexit' : ModelFull.epAt i.base ks = skipFrom (refBytes i st') pv.next := by
                  rw [refBytes_eq_of_step hstepv]
                  exact hexitv
                have ha := IH.2.2.2.2.1 i st' (⟨i.base, cd⟩ : ContainerInput) ks pv.next ir
                  (simInv_of_step (simInv_of_step (simInv_of_step hinv hstep_s) hstep_push)
                    hstepv)
                  (bodyOracle_of_step (bodyOracle_of_step
                    (bodyOracle_of_step hbody hstep_s) hstep_push) hstepv)
                  rfl hfuela hdepth hir hexit' hlev
                have hparse_s : parseValue (refBytes i s) vi.p ir = .done pv := by
                  rw [← hparse]
                  simp only [refBytes_eq_of_step hstepv, refBytes_eq_of_step hstep_push,
                    refBytes_eq_of_step hstep_s]
                obtain ⟨pv', hparse', htok', hval', hnext'⟩ :=
                  parseValue_done_congr hvi hparse_s
                unfold ObjectAfterAgrees at ha
                cases hra : objectAfterFull f (⟨i.base, cd⟩ : ContainerInput) st' ks with
                | mk st'' ks' res' =>
                  rw [hra] at ha
                  first | dsimp only at ha ⊢ | skip
                  cases res' with
                  | ok =>
                    obtain ⟨r, hri, hstepo, htapeo, hcnto, hleo, hexito⟩ := ha
                    have hri' : refMembersAfter (refBytes i s) pv.next ir = .done r := by
                      rw [← hri]
                      simp only [refBytes_eq_of_step hstepv, refBytes_eq_of_step hstep_push,
                        refBytes_eq_of_step hstep_s]
                    obtain ⟨r', hri'', htokr, hmemr, hnextr⟩ :=
                      refMembersAfter_done_congr hnext'.symm hri'
                    let rmem : RefMember quote :=
                      { tokens := kref.token ::
                          [Token.punct Punct.colon ⟨skipFrom (refBytes i s) kref.next, skipFrom (refBytes i s) kref.next + 1⟩] ++
                          pv'.tokens ++ r'.tokens,
                        members := (kref.name, pv'.value) :: r'.members,
                        next := r'.next,
                        consumed := by
                          have h0 := kref.consumed
                          have h1 := skipFrom_ge (refBytes i s) kref.next
                          have h2 := pv'.consumed
                          have h3 := r'.moved
                          have h4 : kref.next < vi.p := by
                            rw [hvi]
                            have ha := skipFrom_ge (refBytes i s) kref.next
                            have hb := skipFrom_ge (refBytes i s)
                              (skipFrom (refBytes i s) kref.next + 1)
                            omega
                          omega }
                    have hrmem : refObjectMember (refBytes i s) quote ir = .done rmem := by
                      unfold refObjectMember
                      rw [hpk]
                      dsimp only
                      rw [if_pos hcolon_byte]
                      rw [hparse']
                      dsimp only
                      rw [hri'']
                      dsimp only [rmem]
                      rfl
                    refine ⟨rmem, hrmem, ?_, ?_, ?_, ?_, ?_⟩
                    · exact ModelFull.step_trans (ModelFull.step_trans
                        (ModelFull.step_trans hstep_s hstep_push) hstepv) hstepo
                    · have htape_s2 : s2.tape = s1.tape ++ [packedWord TAG_COLON
                          (ModelFull.epAt i.base (k + 1)) (ModelFull.epAt i.base (k + 1) + 1)] :=
                        (pushWord_tape_true (Prod.ext rfl hpush)).1
                      rw [htapeo, htapev, htape_s2, htape_s]
                      simp [rmem, htok_s, hcp'.symm, htok', htokr, packedTokens, packedToken,
                        List.append_assoc]
                    · rw [hcnto, hcntv', hcnt_push, hcnt_s]
                      simp only [rmem, htok', htokr, List.length_cons, List.length_append,
                        List.length_nil]
                      omega
                    · exact hleo
                    · rw [hexito]
                      simp only [refBytes_eq_of_step hstepv, refBytes_eq_of_step hstep_push,
                        refBytes_eq_of_step hstep_s, rmem, hnextr]
                  | invalid =>
                    obtain ⟨e, he, hdiag⟩ := ha
                    have he_s : refMembersAfter (refBytes i s) pv.next ir =
                        .fail (.invalid e) := by
                      rw [← he]
                      simp only [refBytes_eq_of_step hstepv, refBytes_eq_of_step hstep_push,
                        refBytes_eq_of_step hstep_s]
                    refine ⟨e, ?_, diagOK_doc (hstepv.frame.1.trans (hdoc2.trans hs1doc)) hdiag⟩
                    unfold refObjectMember
                    rw [hpk]
                    dsimp only
                    rw [if_pos hcolon_byte]
                    rw [hparse']
                    dsimp only
                    rw [refMembersAfter_fail_congr hnext'.symm he_s]
                  | limit =>
                    obtain ⟨off, hoff, he⟩ := ha
                    have he_s : refMembersAfter (refBytes i s) pv.next ir =
                        .fail .depthExceeded := by
                      rw [← he]
                      simp only [refBytes_eq_of_step hstepv, refBytes_eq_of_step hstep_push,
                        refBytes_eq_of_step hstep_s]
                    refine ⟨off, hoff, ?_⟩
                    unfold refObjectMember
                    rw [hpk]
                    dsimp only
                    rw [if_pos hcolon_byte]
                    rw [hparse']
                    dsimp only
                    rw [refMembersAfter_fail_congr hnext'.symm he_s]
                  | aborted => exact ha
              | invalid =>
                rcases hv with ⟨e, he, hdiag⟩ | ⟨pv, hparse, hnext, htend, hscp, hstartp, hsc⟩
                · have he_s : parseValue (refBytes i s) vi.p ir = .fail (.invalid e) := by
                    rw [← he]
                    simp only [refBytes_eq_of_step hstep_push,
                      refBytes_eq_of_step hstep_s]
                  have hfail' := parseValue_fail_congr hvi he_s
                  refine ⟨e, ?_, diagOK_doc (hdoc2.trans hs1doc) hdiag⟩
                  unfold refObjectMember
                  rw [hpk]
                  dsimp only
                  rw [if_pos hcolon_byte]
                  rw [hfail']
                · have hparse_s : parseValue (refBytes i s) vi.p ir = .done pv := by
                    rw [← hparse]
                    simp only [refBytes_eq_of_step hstep_push,
                      refBytes_eq_of_step hstep_s]
                  obtain ⟨pv', hparse', -, -, hnext'⟩ :=
                    parseValue_done_congr hvi hparse_s
                  have hrawn : pv.next < i.base.n := by
                    have := epAt_le_n hinv.spec (k + 3)
                    dsimp only [vi] at hnext
                    omega
                  have hsc_s : docScalar (docU8 s.doc i.base.n) pv.next = true := by
                    rw [hdoc2, hs1doc] at hsc
                    exact hsc
                  obtain ⟨c, hcget, hcsp, hc2, hc5, hc7⟩ :=
                    refBytes_scalar_facts hinv hrawn hsc_s
                  have he := refMembersAfter_fail_of_scalar
                    (bs := refBytes i s) (raw := pv.next) (ir := ir) hcget hcsp hc2 hc7
                  refine ⟨.expectedCloseBrace (skipFrom (refBytes i s) pv.next), ?_, ?_⟩
                  · unfold refObjectMember
                    rw [hpk]
                    dsimp only
                    rw [if_pos hcolon_byte]
                    rw [hparse']
                    dsimp only
                    rw [refMembersAfter_fail_congr hnext'.symm he]
                  · intro _ hex
                    exact absurd hex (by simp [ExactRowClass])
              | limit =>
                obtain ⟨off, hoff, he⟩ := hv
                have he_s : parseValue (refBytes i s) vi.p ir = .fail .depthExceeded := by
                  rw [← he]
                  simp only [refBytes_eq_of_step hstep_push,
                    refBytes_eq_of_step hstep_s]
                have hfail' := parseValue_fail_congr hvi he_s
                refine ⟨off, hoff, ?_⟩
                unfold refObjectMember
                rw [hpk]
                dsimp only
                rw [if_pos hcolon_byte]
                rw [hfail']
              | aborted => exact hv
          · rw [if_neg hpush]
            first | dsimp only | skip
            have hcap1 : s1.count < s1.capacity :=
              count_lt_capacity s1 hinv.nMax (by rw [hs1cap]; exact hinv.capMax)
                hk1n (by omega)
            have hpush' : (pushWord s1 (packedWord TAG_COLON (ModelFull.epAt i.base (k + 1))
                (ModelFull.epAt i.base (k + 1) + 1))).2 = true :=
              (pushWord_spec s1 _).1.mpr hcap1
            exact absurd hpush' hpush
      | invalid =>
        obtain ⟨e, he, hdiag⟩ := hO7
        exact ⟨e, by unfold refObjectMember; rw [he], hdiag⟩
      | limit => exact (by simpa using hO7)
      | aborted => exact (by simpa using hO7)

/-! ## The bundled induction -/

theorem simAll_zero : SimAll 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s vi ir hinv hbody hbase hfuel hdepth hir hk1 hp hip hout hcount
    have := valueFuelAt_pos i.base.ep.length vi.k
    omega
  · intro i s ci k ir hinv hbody hbase hfuel hdepth hir hout hcount
    have := arrayLoopFuelAt_pos i.base.ep.length k
    omega
  · intro i s ci k ir hinv hbody hbase hfuel hdepth hir hout hcount
    have := objectLoopFuelAt_pos i.base.ep.length k
    omega
  · intro i s ci k raw ir hinv hbody hbase hfuel hdepth hir hep hcount
    have := arrayAfterFuelAt_pos i.base.ep.length k
    omega
  · intro i s ci k raw ir hinv hbody hbase hfuel hdepth hir hep hcount
    have := objectAfterFuelAt_pos i.base.ep.length k
    omega
  · intro i s ci k quote ir hinv hbody hbase hfuel hdepth hir hk1 hprev hqn hquote hout hcount
    have := objectKeyFuelAt_pos i.base.ep.length k
    omega

theorem simAll : ∀ f, SimAll f
  | 0 => simAll_zero
  | f + 1 =>
      ⟨valueAt_succ f (simAll f), arrayLoop_succ f (simAll f),
       objectLoop_succ f (simAll f), arrayAfter_succ f (simAll f),
       objectAfter_succ f (simAll f), objectKey_succ f (simAll f)⟩

/-! ## The six public theorems -/

theorem valueAt_sim : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (vi : ValueInput) (ir : Nat),
    SimInv i s → BodyOracle i s →
    vi.base = i.base →
    valueFuelAt i.base.ep.length vi.k ≤ f →
    vi.depth ≤ Limits.default.maxDepth →
    ir = Limits.default.maxDepth - vi.depth →
    1 ≤ vi.k →
    vi.p = ModelFull.epAt i.base (vi.k - 1) →
    vi.ip = ModelFull.epAt i.base vi.k →
    (alignCarry (docU8 s.doc i.base.n) vi.p).inside = false →
    s.count < vi.k →
    ValueAgrees i s f vi ir :=
  fun f => (simAll f).1

theorem arrayLoop_sim : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k ir : Nat),
    SimInv i s → BodyOracle i s →
    ci.base = i.base →
    arrayLoopFuelAt i.base.ep.length k ≤ f →
    ci.depth ≤ Limits.default.maxDepth →
    ir = Limits.default.maxDepth - ci.depth →
    (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
    s.count ≤ k →
    ArrayLoopAgrees i s f ci k ir :=
  fun f => (simAll f).2.1

theorem objectLoop_sim : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k ir : Nat),
    SimInv i s → BodyOracle i s →
    ci.base = i.base →
    objectLoopFuelAt i.base.ep.length k ≤ f →
    ci.depth ≤ Limits.default.maxDepth →
    ir = Limits.default.maxDepth - ci.depth →
    (alignCarry (docU8 s.doc i.base.n) (ModelFull.epAt i.base k)).inside = false →
    s.count ≤ k →
    ObjectLoopAgrees i s f ci k ir :=
  fun f => (simAll f).2.2.1

theorem arrayAfter_sim : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k raw ir : Nat),
    SimInv i s → BodyOracle i s →
    ci.base = i.base →
    arrayAfterFuelAt i.base.ep.length k ≤ f →
    ci.depth ≤ Limits.default.maxDepth →
    ir = Limits.default.maxDepth - ci.depth →
    ModelFull.epAt i.base k = skipFrom (refBytes i s) raw →
    s.count ≤ k →
    ArrayAfterAgrees i s f ci k raw ir :=
  fun f => (simAll f).2.2.2.1

theorem objectAfter_sim : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k raw ir : Nat),
    SimInv i s → BodyOracle i s →
    ci.base = i.base →
    objectAfterFuelAt i.base.ep.length k ≤ f →
    ci.depth ≤ Limits.default.maxDepth →
    ir = Limits.default.maxDepth - ci.depth →
    ModelFull.epAt i.base k = skipFrom (refBytes i s) raw →
    s.count ≤ k →
    ObjectAfterAgrees i s f ci k raw ir :=
  fun f => (simAll f).2.2.2.2.1

theorem objectKey_sim : ∀ (f : Nat) (i : EntryInput) (s : PhaseState)
    (ci : ContainerInput) (k quote ir : Nat),
    SimInv i s → BodyOracle i s →
    ci.base = i.base →
    objectKeyFuelAt i.base.ep.length k ≤ f →
    ci.depth ≤ Limits.default.maxDepth →
    ir = Limits.default.maxDepth - ci.depth →
    1 ≤ k →
    ModelFull.epAt i.base (k - 1) = quote →
    quote < i.base.n →
    s.doc.getD quote 0 = 0x22 →
    (alignCarry (docU8 s.doc i.base.n) quote).inside = false →
    s.count < k →
    ObjectKeyAgrees i s f ci k quote ir :=
  fun f => (simAll f).2.2.2.2.2

/-! ## Witnesses: the loop outside-carry hypotheses are necessary -/

def wArrayDoc : List Nat := [0x22, 0x22, 0x80, 0x5D]

def wArrayBase : PhaseInput :=
  { n := 4, ep := entryArray wArrayDoc 4, xp := [], nxp := 0, depthLimit := 128 }

def wArrayState : PhaseState :=
  { doc := wArrayDoc, win := wArrayDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def wArrayInput : EntryInput :=
  { cfg := cfgNopol, base := wArrayBase }

def wArrayCI : ContainerInput := { base := wArrayBase, depth := 1 }

theorem wArray_simInv : SimInv wArrayInput wArrayState := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, rfl, ?_, rfl⟩
  intro j hj
  have hj4 : j < 4 := by simpa [wArrayInput, wArrayBase] using hj
  match j, hj4 with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | k + 4, hk => omega

theorem wArray_bodyAt_start : BodyVerdictAt wArrayDoc 4 0 1 := by
  unfold BodyVerdictAt
  have hproj : (match scanCharsEnd (docView wArrayDoc 4) (0 + 1) 0 with
      | .ok (_, s) => some s.val | .error _ => none) = some 2 := by decide +kernel
  have hok : (match scanCharsEnd (docView wArrayDoc 4) (0 + 1) 0 with
      | .ok _ => true | .error _ => false) = true := by decide +kernel
  rw [if_pos (by decide)]
  split
  · rename_i cs stop heq
    refine ⟨by decide +kernel, ?_⟩
    have hp := hproj
    rw [heq] at hp
    simpa using hp
  · rename_i e heq
    rw [heq] at hok
    exact absurd hok (by simp)

theorem wArray_bodyOracle : BodyOracle wArrayInput wArrayState := by
  intro k hk hout hq
  have hk12 : k < 12 := by
    simpa [wArrayInput, wArrayBase, entryArray_length] using hk
  have h0 : ModelFull.epAt wArrayInput.base 0 = 0 := by with_unfolding_all rfl
  have h1 : ModelFull.epAt wArrayInput.base 1 = 1 := by with_unfolding_all rfl
  match k with
  | 0 => rw [h0, h1]; exact wArray_bodyAt_start
  | 1 => exact absurd hout (by with_unfolding_all decide)
  | 2 => exact absurd hq (by with_unfolding_all decide)
  | 3 => exact absurd hq (by with_unfolding_all decide)
  | k + 4 =>
    have hge : (stage1Positions (docU8 wArrayDoc 4)).length ≤ k + 4 := by
      have := stage1Positions_docU8_length_le wArrayDoc 4
      omega
    have hkn : k + 4 < 4 + 8 := by omega
    have hep : ModelFull.epAt wArrayInput.base (k + 4) = 4 := by
      change ModelFull.epAt wArrayBase (k + 4) = 4
      rw [ModelFull.epAt_of_lt (by rw [wArrayBase, entryArray_length]; omega), wArrayBase]
      exact entryArray_sentinel wArrayDoc 4 (k + 4) hge hkn
    exact absurd hq (by rw [hep]; with_unfolding_all decide)

theorem wArray_model_ok : (arrayLoopFull 29 wArrayCI wArrayState 1).res = .ok := by
  with_unfolding_all rfl

theorem wArray_parseKey_fail :
    ∃ e, LeanLLVM.JSON.parseKey (docView wArrayDoc 4) 1 = .fail (.invalid e) :=
  ⟨_, by with_unfolding_all rfl⟩

theorem wArray_parseValue_fail :
    ∃ e, LeanLLVM.JSON.parseValue (docView wArrayDoc 4) 1 127 = .fail (.invalid e) := by
  obtain ⟨e, he⟩ := wArray_parseKey_fail
  have hb : (docView wArrayDoc 4)[1]? = some 0x22 := by with_unfolding_all rfl
  exact ⟨e, by rw [parseValue_quote_eq hb, parseString_eq, he]⟩

theorem wArray_ref_fail :
    ∃ e, refArrayInside (docView wArrayDoc 4) 1 127 = .fail (.invalid e) := by
  obtain ⟨e, he⟩ := wArray_parseValue_fail
  have hb : ByteAtB (docView wArrayDoc 4) 1 0x5D = false := by with_unfolding_all rfl
  exact ⟨e, by unfold refArrayInside; rw [if_neg (by rw [hb]; simp), he]⟩

theorem wArray_ref_not_done :
    ¬ ∃ r : RefInside 1, refArrayInside (docView wArrayDoc 4) 1 127 = .done r := by
  rintro ⟨r, hr⟩
  obtain ⟨e, he⟩ := wArray_ref_fail
  rw [he] at hr
  cases hr

theorem wArray_not_agrees :
    ¬ ArrayLoopAgrees wArrayInput wArrayState 29 wArrayCI 1 127 := by
  intro h
  have hok : (arrayLoopFull 29 wArrayCI wArrayState 1).res = .ok := wArray_model_ok
  have hrb : refBytes wArrayInput wArrayState = docView wArrayDoc 4 := rfl
  unfold ArrayLoopAgrees at h
  generalize hfull : arrayLoopFull 29 wArrayCI wArrayState 1 = o at h hok
  cases o with
  | mk st' ks res =>
    dsimp only at hok
    subst hok
    rw [hrb] at h
    rcases h with ⟨r, hdone, -⟩
    exact wArray_ref_not_done ⟨r, hdone⟩

/-- The array loop's outside-carry hypothesis is necessary: the closing-quote
entry `1` makes the model accept `[",",0x80,]` while the reference fails. -/
theorem arrayLoop_hout_needed :
    SimInv wArrayInput wArrayState ∧ BodyOracle wArrayInput wArrayState ∧
      (alignCarry (docU8 wArrayState.doc 4) (ModelFull.epAt wArrayBase 1)).inside = true ∧
      ¬ ArrayLoopAgrees wArrayInput wArrayState 29 wArrayCI 1 127 :=
  ⟨wArray_simInv, wArray_bodyOracle, by with_unfolding_all decide, wArray_not_agrees⟩

def wObjectDoc : List Nat := [0x22, 0x22, 0x80, 0x3A, 0x31, 0x7D]

def wObjectBase : PhaseInput :=
  { n := 6, ep := entryArray wObjectDoc 6, xp := [], nxp := 0, depthLimit := 128 }

def wObjectState : PhaseState :=
  { doc := wObjectDoc, win := wObjectDoc, scratch := [], tape := [], count := 0,
    capacity := Limits.default.maxTokens, anyHi := false, error := none, refusal := none }

def wObjectInput : EntryInput :=
  { cfg := cfgNopol, base := wObjectBase }

def wObjectCI : ContainerInput := { base := wObjectBase, depth := 1 }

theorem wObject_simInv : SimInv wObjectInput wObjectState := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, rfl, ?_, rfl⟩
  intro j hj
  have hj6 : j < 6 := by simpa [wObjectInput, wObjectBase] using hj
  match j, hj6 with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | k + 6, hk => omega

theorem wObject_bodyAt_start : BodyVerdictAt wObjectDoc 6 0 1 := by
  unfold BodyVerdictAt
  have hproj : (match scanCharsEnd (docView wObjectDoc 6) (0 + 1) 0 with
      | .ok (_, s) => some s.val | .error _ => none) = some 2 := by decide +kernel
  have hok : (match scanCharsEnd (docView wObjectDoc 6) (0 + 1) 0 with
      | .ok _ => true | .error _ => false) = true := by decide +kernel
  rw [if_pos (by decide)]
  split
  · rename_i cs stop heq
    refine ⟨by decide +kernel, ?_⟩
    have hp := hproj
    rw [heq] at hp
    simpa using hp
  · rename_i e heq
    rw [heq] at hok
    exact absurd hok (by simp)

theorem wObject_bodyOracle : BodyOracle wObjectInput wObjectState := by
  intro k hk hout hq
  have hk14 : k < 14 := by
    simpa [wObjectInput, wObjectBase, entryArray_length] using hk
  have h0 : ModelFull.epAt wObjectInput.base 0 = 0 := by with_unfolding_all rfl
  have h1 : ModelFull.epAt wObjectInput.base 1 = 1 := by with_unfolding_all rfl
  match k with
  | 0 => rw [h0, h1]; exact wObject_bodyAt_start
  | 1 => exact absurd hout (by with_unfolding_all decide)
  | 2 => exact absurd hq (by with_unfolding_all decide)
  | 3 => exact absurd hq (by with_unfolding_all decide)
  | 4 => exact absurd hq (by with_unfolding_all decide)
  | 5 => exact absurd hq (by with_unfolding_all decide)
  | k + 6 =>
    have hge : (stage1Positions (docU8 wObjectDoc 6)).length ≤ k + 6 := by
      have := stage1Positions_docU8_length_le wObjectDoc 6
      omega
    have hkn : k + 6 < 6 + 8 := by omega
    have hep : ModelFull.epAt wObjectInput.base (k + 6) = 6 := by
      change ModelFull.epAt wObjectBase (k + 6) = 6
      rw [ModelFull.epAt_of_lt (by rw [wObjectBase, entryArray_length]; omega), wObjectBase]
      exact entryArray_sentinel wObjectDoc 6 (k + 6) hge hkn
    exact absurd hq (by rw [hep]; with_unfolding_all decide)

theorem wObject_model_ok : (objectLoopFull 31 wObjectCI wObjectState 1).res = .ok := by
  with_unfolding_all rfl

theorem wObject_parseKey_fail :
    ∃ e, LeanLLVM.JSON.parseKey (docView wObjectDoc 6) 1 = .fail (.invalid e) :=
  ⟨_, by with_unfolding_all rfl⟩

theorem wObject_ref_member_fail :
    ∃ e, refObjectMember (docView wObjectDoc 6) 1 127 = .fail (.invalid e) := by
  obtain ⟨e, he⟩ := wObject_parseKey_fail
  exact ⟨e, by unfold refObjectMember; rw [he]⟩

theorem wObject_ref_fail :
    ∃ e, refObjectInside (docView wObjectDoc 6) 1 127 = .fail (.invalid e) := by
  obtain ⟨e, he⟩ := wObject_ref_member_fail
  have hb : ByteAtB (docView wObjectDoc 6) 1 0x7D = false := by with_unfolding_all rfl
  exact ⟨e, by unfold refObjectInside; rw [if_neg (by rw [hb]; simp), he]⟩

theorem wObject_ref_not_done :
    ¬ ∃ r : RefInside 1, refObjectInside (docView wObjectDoc 6) 1 127 = .done r := by
  rintro ⟨r, hr⟩
  obtain ⟨e, he⟩ := wObject_ref_fail
  rw [he] at hr
  cases hr

theorem wObject_not_agrees :
    ¬ ObjectLoopAgrees wObjectInput wObjectState 31 wObjectCI 1 127 := by
  intro h
  have hok : (objectLoopFull 31 wObjectCI wObjectState 1).res = .ok := wObject_model_ok
  have hrb : refBytes wObjectInput wObjectState = docView wObjectDoc 6 := rfl
  unfold ObjectLoopAgrees at h
  generalize hfull : objectLoopFull 31 wObjectCI wObjectState 1 = o at h hok
  cases o with
  | mk st' ks res =>
    dsimp only at hok
    subst hok
    rw [hrb] at h
    rcases h with ⟨r, hdone, -⟩
    exact wObject_ref_not_done ⟨r, hdone⟩

/-- The object loop's outside-carry hypothesis is necessary on the same shape. -/
theorem objectLoop_hout_needed :
    SimInv wObjectInput wObjectState ∧ BodyOracle wObjectInput wObjectState ∧
      (alignCarry (docU8 wObjectState.doc 6) (ModelFull.epAt wObjectBase 1)).inside = true ∧
      ¬ ObjectLoopAgrees wObjectInput wObjectState 31 wObjectCI 1 127 :=
  ⟨wObject_simInv, wObject_bodyOracle, by with_unfolding_all decide, wObject_not_agrees⟩

/-! ## Axiom census -/

#print axioms ValueAgrees
#print axioms ArrayLoopAgrees
#print axioms ObjectLoopAgrees
#print axioms ArrayAfterAgrees
#print axioms ObjectAfterAgrees
#print axioms ObjectKeyAgrees
#print axioms valueMeasure
#print axioms arrayLoopMeasure
#print axioms objectLoopMeasure
#print axioms arrayAfterMeasure
#print axioms objectAfterMeasure
#print axioms objectKeyMeasure
#print axioms refBytes_length
#print axioms refBytes_eq_of_step
#print axioms bodyOracle_of_step
#print axioms refBytes_lookup
#print axioms refBytes_getElem?
#print axioms byteAtB_refBytes
#print axioms byteAtB_refBytes_false
#print axioms refBytes_getElem?_none
#print axioms parseElemsTail_of_not_comma
#print axioms parseMembersTail_of_not_comma
#print axioms parseElemsTail_of_none
#print axioms parseMembersTail_of_none
#print axioms parseElemsTail_comma
#print axioms parseMembersTail_comma
#print axioms parseValue_none
#print axioms parseKey_of_not_quote
#print axioms parseKey_of_none
#print axioms refElemsAfter_fail_of_tail_fail
#print axioms refMembersAfter_fail_of_tail_fail
#print axioms refElemsAfter_done_spec
#print axioms refElemsAfter_comma_limit
#print axioms refMembersAfter_done_spec
#print axioms refElemsAfter_fail_of_scalar
#print axioms refMembersAfter_fail_of_scalar
#print axioms refArrayInside_done_spec
#print axioms refObjectMember_done_spec
#print axioms refObjectInside_done_spec
#print axioms docEntry_of_epAt
#print axioms alignCarry_outside_of_epAt_delim
#print axioms ofNat_ne_of_ne
#print axioms scalarStart_byte_classes
#print axioms docScalar_of_scalarStart
#print axioms packedTokens_append
#print axioms packedTokens_cons
#print axioms SimAll
#print axioms refObjectInside_done_congr
#print axioms refObjectInside_fail_congr
#print axioms refArrayInside_done_congr
#print axioms refArrayInside_fail_congr
#print axioms scalarStart_false_num
#print axioms scalarStart_false_lit
#print axioms valueAt_succ
#print axioms isDelimB_false_facts
#print axioms refBytes_scalar_facts
#print axioms arrayLoop_succ
#print axioms objectLoop_succ
#print axioms arrayAfter_succ
#print axioms refMembersAfterCommaRecord
#print axioms refMembersAfter_comma_eq
#print axioms objectAfter_succ
#print axioms parseValue_done_congr
#print axioms parseValue_fail_congr
#print axioms refMembersAfter_done_congr
#print axioms refMembersAfter_fail_congr
#print axioms objectKey_succ
#print axioms simAll_zero
#print axioms simAll
#print axioms valueAt_sim
#print axioms arrayLoop_sim
#print axioms objectLoop_sim
#print axioms arrayAfter_sim
#print axioms objectAfter_sim
#print axioms objectKey_sim
#print axioms wArrayDoc
#print axioms wArrayBase
#print axioms wArrayState
#print axioms wArrayInput
#print axioms wArrayCI
#print axioms wArray_simInv
#print axioms wArray_bodyAt_start
#print axioms wArray_bodyOracle
#print axioms wArray_model_ok
#print axioms wArray_parseKey_fail
#print axioms wArray_parseValue_fail
#print axioms wArray_ref_fail
#print axioms wArray_ref_not_done
#print axioms wArray_not_agrees
#print axioms arrayLoop_hout_needed
#print axioms wObjectDoc
#print axioms wObjectBase
#print axioms wObjectState
#print axioms wObjectInput
#print axioms wObjectCI
#print axioms wObject_simInv
#print axioms wObject_bodyAt_start
#print axioms wObject_bodyOracle
#print axioms wObject_model_ok
#print axioms wObject_parseKey_fail
#print axioms wObject_ref_member_fail
#print axioms wObject_ref_fail
#print axioms wObject_ref_not_done
#print axioms wObject_not_agrees
#print axioms objectLoop_hout_needed

end Zjson.ParserProof.ReferenceFull
