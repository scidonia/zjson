/-
# The finite push-form table

Every recorded tape record is a packed `(tag, start, stop)` word. The table
records the model's push forms — container opens and closes, comma, colon,
number, the three literals, and the string body — with the pinned guards, and
`TokenWithin` bounds the tag to the packed word's 4-bit field and the span to
the input length.

Anchors: `walk.zig:453,464,511,538,553,559,603,624,634,662,672` (single-byte
pushes), `:711` (number), `:750,752,755` (literals), `:332,406` (`Writer.push`
string), `Zjson/JsonSurface/Writer/Contract.lean:13-15` (`packedWord`),
`Zjson/ParserProof/Core/State.lean:136` (`TapePush`),
`Zjson/ParserProof/Agreement/ContractScalar.lean:98` (`neLitRef_accept_len`).
-/
import Zjson.ParserProof.Core.State
import Zjson.ParserProof.Core.Phases
import Zjson.JsonSurface.Writer.Contract
import Zjson.ParserProof.Agreement.Defs
import Zjson.ParserProof.ModelFull.Numbers
import Zjson.ParserProof.Agreement.ContractScalar

set_option autoImplicit false

namespace Zjson.ParserProof.Provenance

open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement
open Zjson.JsonSurface.Writer (packedWord)
open Zjson.ParserProof.ModelFull (pushWord pushWord_tape_true)

/-- A recorded token is inside the input: the tag fits the packed word's 4-bit
field, the span is ordered, and its stop is at most the input length. -/
def TokenWithin (n tag start stop : Nat) : Prop :=
  tag < 16 ∧ start ≤ stop ∧ stop ≤ n

/-- A packed word is within the input when it has a decomposition whose token is
within. -/
def WordWithin (n w : Nat) : Prop :=
  ∃ tag start stop, w = packedWord tag start stop ∧ TokenWithin n tag start stop

/-- Every record on the tape is within the input. -/
def TapeWithin (n : Nat) (s : PhaseState) : Prop := ∀ w ∈ s.tape, WordWithin n w

/-- The model's recorded push forms, with the pinned guards. -/
inductive Emitted (s : PhaseState) (n : Nat) : Nat → Nat → Nat → Prop where
  | openObject {p : Nat} (hp : p < n) : Emitted s n TAG_OPEN_OBJECT p (p + 1)
  | openArray {p : Nat} (hp : p < n) : Emitted s n TAG_OPEN_ARRAY p (p + 1)
  | closeObject {p : Nat} (hp : p < n) : Emitted s n TAG_CLOSE_OBJECT p (p + 1)
  | closeArray {p : Nat} (hp : p < n) : Emitted s n TAG_CLOSE_ARRAY p (p + 1)
  | comma {p : Nat} (hp : p < n) : Emitted s n TAG_COMMA p (p + 1)
  | colon {p : Nat} (hp : p < n) : Emitted s n TAG_COLON p (p + 1)
  | number {p ip : Nat} (hp : p < ip) (hn : ip ≤ n) :
      Emitted s n TAG_NUMBER p (scalarEnd s p ip)
  | literalTrue {p ip : Nat} {q : List Nat}
      (hacc : (neLitRef ⟨false, q, ip - p, LIT_TRUE, 4⟩).1 = true)
      (hle : p ≤ ip) (hn : ip ≤ n) : Emitted s n TAG_TRUE p (p + 4)
  | literalFalse {p ip : Nat} {q : List Nat}
      (hacc : (neLitRef ⟨false, q, ip - p, LIT_FALSE, 5⟩).1 = true)
      (hle : p ≤ ip) (hn : ip ≤ n) : Emitted s n TAG_FALSE p (p + 5)
  | literalNull {p ip : Nat} {q : List Nat}
      (hacc : (neLitRef ⟨false, q, ip - p, LIT_NULL, 4⟩).1 = true)
      (hle : p ≤ ip) (hn : ip ≤ n) : Emitted s n TAG_NULL p (p + 4)
  | string {q c : Nat} (hq : q < c) (hc : c < n) : Emitted s n TAG_STRING q (c + 1)

/-! ## Bounds on the lexeme-end scan -/

private theorem findSome_getD_ge {L : List Nat} {f : Nat → Option Nat} {d p : Nat}
    (hd : p ≤ d) (hf : ∀ j ∈ L, ∀ x, f j = some x → p ≤ x) :
    p ≤ (L.findSome? f).getD d := by
  induction L with
  | nil =>
      have hnil : (List.findSome? f []).getD d = d := rfl
      rw [hnil]
      exact hd
  | cons a as ih =>
      by_cases ha : f a = none
      · have hfs : List.findSome? f (a :: as) = List.findSome? f as := by
          simp [List.findSome?, ha]
        rw [hfs]
        exact ih (fun j hj x hx => hf j (by simp [hj]) x hx)
      · obtain ⟨x, hx⟩ : ∃ x, f a = some x := by
          cases hfx : f a with
          | none => exact absurd hfx ha
          | some x => exact ⟨x, rfl⟩
        have hfs : List.findSome? f (a :: as) = some x := by
          simp [List.findSome?, hx]
        rw [hfs]
        exact hf a (by simp) x hx
#print axioms findSome_getD_ge

private theorem findSome_getD_le {L : List Nat} {f : Nat → Option Nat} {d q : Nat}
    (hd : d ≤ q) (hf : ∀ j ∈ L, ∀ x, f j = some x → x ≤ q) :
    (L.findSome? f).getD d ≤ q := by
  induction L with
  | nil =>
      have hnil : (List.findSome? f []).getD d = d := rfl
      rw [hnil]
      exact hd
  | cons a as ih =>
      by_cases ha : f a = none
      · have hfs : List.findSome? f (a :: as) = List.findSome? f as := by
          simp [List.findSome?, ha]
        rw [hfs]
        exact ih (fun j hj x hx => hf j (by simp [hj]) x hx)
      · obtain ⟨x, hx⟩ : ∃ x, f a = some x := by
          cases hfx : f a with
          | none => exact absurd hfx ha
          | some x => exact ⟨x, rfl⟩
        have hfs : List.findSome? f (a :: as) = some x := by
          simp [List.findSome?, hx]
        rw [hfs]
        exact hf a (by simp) x hx
#print axioms findSome_getD_le

theorem scalarEnd_ge {s : PhaseState} {p ip : Nat} : p ≤ scalarEnd s p ip := by
  unfold scalarEnd
  by_cases h1 : ip > p ∧ (isWsSpace (s.doc.getD (ip - 1) 0) = false)
  · rw [if_pos h1]
    omega
  · rw [if_neg h1]
    by_cases h2 : p < ip
    · rw [if_pos h2]
      refine findSome_getD_ge (d := ip) (by omega) ?_
      intro j _ x hx
      by_cases hw : isWsSpace (s.doc.getD (p + j) 0) = true
      · rw [if_pos hw] at hx
        have hx' : p + j = x := Option.some.inj hx
        omega
      · rw [if_neg hw] at hx
        cases hx
    · rw [if_neg h2]
      omega
#print axioms scalarEnd_ge

theorem scalarEnd_le {s : PhaseState} {p ip : Nat} (h : p ≤ ip) :
    scalarEnd s p ip ≤ ip := by
  unfold scalarEnd
  by_cases h1 : ip > p ∧ (isWsSpace (s.doc.getD (ip - 1) 0) = false)
  · rw [if_pos h1]
    exact Nat.le_refl ip
  · rw [if_neg h1]
    by_cases h2 : p < ip
    · rw [if_pos h2]
      refine findSome_getD_le (d := ip) (q := ip) (Nat.le_refl ip) ?_
      intro j hj x hx
      by_cases hw : isWsSpace (s.doc.getD (p + j) 0) = true
      · rw [if_pos hw] at hx
        have hx' : p + j = x := Option.some.inj hx
        have hj' : j < ip - p := List.mem_range.mp hj
        omega
      · rw [if_neg hw] at hx
        cases hx
    · rw [if_neg h2]
      omega
#print axioms scalarEnd_le

/-! ## Literal stop and token forms -/

theorem literalStop_true {p ip : Nat} {q : List Nat}
    (hacc : (neLitRef ⟨false, q, ip - p, LIT_TRUE, 4⟩).1 = true)
    (hle : p ≤ ip) : p + 4 = ip := by
  have hlen : ip - p = 4 :=
    neLitRef_accept_len ⟨false, q, ip - p, LIT_TRUE, 4⟩ hacc
  omega
#print axioms literalStop_true

theorem literalStop_false {p ip : Nat} {q : List Nat}
    (hacc : (neLitRef ⟨false, q, ip - p, LIT_FALSE, 5⟩).1 = true)
    (hle : p ≤ ip) : p + 5 = ip := by
  have hlen : ip - p = 5 :=
    neLitRef_accept_len ⟨false, q, ip - p, LIT_FALSE, 5⟩ hacc
  omega
#print axioms literalStop_false

theorem literalStop_null {p ip : Nat} {q : List Nat}
    (hacc : (neLitRef ⟨false, q, ip - p, LIT_NULL, 4⟩).1 = true)
    (hle : p ≤ ip) : p + 4 = ip := by
  have hlen : ip - p = 4 :=
    neLitRef_accept_len ⟨false, q, ip - p, LIT_NULL, 4⟩ hacc
  omega
#print axioms literalStop_null

theorem coveredLiteralToken_within {n c : Nat} (h : n = literalLenOf c) :
    TokenWithin n (literalTag c) 0 (literalLenOf c) := by
  refine ⟨?_, Nat.zero_le _, ?_⟩
  · unfold literalTag
    split
    · decide
    · split
      · decide
      · split
        · decide
        · decide
  · omega
#print axioms coveredLiteralToken_within

theorem tokenWithin_one {n tag p : Nat} (htag : tag < 16) (h : p < n) :
    TokenWithin n tag p (p + 1) :=
  ⟨htag, by omega, by omega⟩
#print axioms tokenWithin_one

theorem tokenWithin_string {n q c : Nat} (hq : q < c) (hc : c < n) :
    TokenWithin n TAG_STRING q (c + 1) :=
  ⟨by decide, by omega, by omega⟩
#print axioms tokenWithin_string

theorem tokenWithin_number {s : PhaseState} {n p ip : Nat}
    (hp : p ≤ ip) (hn : ip ≤ n) :
    TokenWithin n TAG_NUMBER p (scalarEnd s p ip) :=
  ⟨by decide, scalarEnd_ge, Nat.le_trans (scalarEnd_le hp) hn⟩
#print axioms tokenWithin_number

theorem emitted_tokenWithin {s : PhaseState} {n tag start stop : Nat}
    (h : Emitted s n tag start stop) : TokenWithin n tag start stop := by
  induction h with
  | openObject hp => exact ⟨by decide, by omega, by omega⟩
  | openArray hp => exact ⟨by decide, by omega, by omega⟩
  | closeObject hp => exact ⟨by decide, by omega, by omega⟩
  | closeArray hp => exact ⟨by decide, by omega, by omega⟩
  | comma hp => exact ⟨by decide, by omega, by omega⟩
  | colon hp => exact ⟨by decide, by omega, by omega⟩
  | number hp hn => exact tokenWithin_number (Nat.le_of_lt hp) hn
  | literalTrue hacc hle hn =>
      refine ⟨by decide, by omega, ?_⟩
      rw [literalStop_true hacc hle]
      exact hn
  | literalFalse hacc hle hn =>
      refine ⟨by decide, by omega, ?_⟩
      rw [literalStop_false hacc hle]
      exact hn
  | literalNull hacc hle hn =>
      refine ⟨by decide, by omega, ?_⟩
      rw [literalStop_null hacc hle]
      exact hn
  | string hq hc => exact ⟨by decide, by omega, by omega⟩
#print axioms emitted_tokenWithin

/-! ## Preservation by the push primitives -/

theorem tapeWithin_push {n : Nat} {s s' : PhaseState} {tag start stop : Nat}
    (h : TapePush s s' tag start stop) (ht : TokenWithin n tag start stop)
    (hs : TapeWithin n s) : TapeWithin n s' := by
  obtain ⟨htape, _⟩ := h
  intro w hw
  rw [htape] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hs w hw
  · rw [List.mem_singleton] at hw
    subst w
    exact ⟨tag, start, stop, rfl, ht⟩
#print axioms tapeWithin_push

theorem tapeWithin_acceptPush {n : Nat} {s s' : PhaseState} {tag start stop : Nat}
    (h : AcceptPush s s' tag start stop) (ht : TokenWithin n tag start stop)
    (hs : TapeWithin n s) : TapeWithin n s' :=
  tapeWithin_push h.1 ht hs
#print axioms tapeWithin_acceptPush

theorem tapeWithin_acceptPushBody {n : Nat} {s s' : PhaseState} {tag start stop : Nat}
    (h : AcceptPushBody s s' tag start stop) (ht : TokenWithin n tag start stop)
    (hs : TapeWithin n s) : TapeWithin n s' :=
  tapeWithin_push h.1 ht hs
#print axioms tapeWithin_acceptPushBody

theorem tapeWithin_pushWord {n : Nat} {s s' : PhaseState} {w : Nat}
    (h : pushWord s w = (s', true)) (hw : WordWithin n w)
    (hs : TapeWithin n s) : TapeWithin n s' := by
  have htape : s'.tape = s.tape ++ [w] := (pushWord_tape_true h).1
  intro v hv
  rw [htape] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hs v hv
  · obtain rfl := List.mem_singleton.mp hv
    exact hw
#print axioms tapeWithin_pushWord

theorem tapeWithin_append {n : Nat} {s : PhaseState} {extra : List Nat}
    (hs : TapeWithin n s) (he : ∀ w ∈ extra, WordWithin n w) {s' : PhaseState}
    (htape : s'.tape = s.tape ++ extra) : TapeWithin n s' := by
  intro w hw
  rw [htape] at hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hs w hw
  · exact he w hw
#print axioms tapeWithin_append

/-! ## Witness and negative controls -/

private def witnessDoc : List Nat := [0x74, 0x72, 0x75, 0x65]

private def witnessState : PhaseState :=
  { doc := witnessDoc
    win := witnessDoc
    scratch := []
    tape := []
    count := 0
    capacity := 1
    anyHi := false
    error := none
    refusal := none }

/-- Witness: the `true` literal is one recorded push form. -/
example : Emitted witnessState 4 TAG_TRUE 0 4 :=
  Emitted.literalTrue (s := witnessState) (n := 4) (p := 0) (ip := 4) (q := witnessDoc)
    (by decide) (by omega) (by omega)

/-- Witness: the literal keyword's token form is within its own length. -/
example : TokenWithin 4 (literalTag 0x74) 0 (literalLenOf 0x74) :=
  coveredLiteralToken_within (n := 4) rfl

/-- Witness: the packed literal word is within the input; the decomposition uses
the 4-bit tag bound. -/
example : WordWithin 4 (packedWord TAG_TRUE 0 4) :=
  ⟨TAG_TRUE, 0, 4, rfl, ⟨by decide, by omega, by omega⟩⟩

/-- Witness: `TapeWithin` is preserved by a recorded push of the literal word. -/
example : TapeWithin 4 { witnessState with tape := [packedWord TAG_TRUE 0 4], count := 1 } := by
  have ht : TokenWithin 4 TAG_TRUE 0 4 := ⟨by decide, by omega, by omega⟩
  have hpush : TapePush witnessState
      { witnessState with tape := [packedWord TAG_TRUE 0 4], count := 1 } TAG_TRUE 0 4 :=
    ⟨by simp [witnessState], by simp [witnessState]⟩
  have hs : TapeWithin 4 witnessState := by
    intro w hw
    simp [witnessState] at hw
  exact tapeWithin_push hpush ht hs

/-- Negative control: a stop past `n` is not within, so the token relation is
not universal. -/
example : ¬ TokenWithin 4 TAG_TRUE 0 5 := by
  intro h
  have := h.2.2
  omega

end Zjson.ParserProof.Provenance
