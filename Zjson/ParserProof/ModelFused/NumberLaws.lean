/-
# The literal and number leaves

Soundness and completeness of `literalAt` and `numberAt` against the RFC 8259
grammar `ValueAt`.  The fused leaves are one-token scans: they check the grammar
and then require a token-run boundary (`isRunEnd`, or end of input) at the token's
end, so the completeness statements carry that boundary as `RunEndAt`.  A grammar
derivation alone does not force it: `1a` derives the number `1` ending before the
`a`, and `true1` derives `true` ending before the `1`, while the fused scan
refuses both.
-/
import Zjson.ParserProof.ModelFused.LeafContracts

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## The token-run boundary -/

/-- A token-run end is never a number constituent. -/
theorem isRunEnd_numConstituent_false {b : UInt8} (h : isRunEnd b = true) :
    NumConstituent b = false := by
  simp only [isRunEnd, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- A token-run end is never a decimal digit. -/
theorem isRunEnd_isDigit_false {b : UInt8} (h : isRunEnd b = true) :
    isDigit b = false := by
  simp only [isRunEnd, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- The fused digit test is the grammar's. -/
theorem isDigit_eq_IsDigitB (b : UInt8) : isDigit b = IsDigitB b := rfl

/-- The token-run boundary is what the number scan's endpoint needs. -/
theorem numberStop_of_runEndAt {bs : Bytes} {j : Nat} (h : RunEndAt bs j) :
    NumberStop bs j := by
  intro c rest hd
  have hhead := congrArg ByteString.head? hd
  have hjc : bs[j]? = some c := by
    simpa [ByteString.head?_drop, ByteString.head?_cons] using hhead
  rcases h with hnone | ⟨b, hb, hrun⟩
  · rw [hnone] at hjc
    exact absurd hjc (by simp)
  · rw [hb] at hjc
    have hcb : c = b := (Option.some.inj hjc).symm
    rw [hcb]
    exact isRunEnd_numConstituent_false hrun

/-! ## The prefix test -/

/-- The index-wise prefix test finds no mismatch exactly at the pattern's bytes. -/
theorem literalCheck_none_getElem? (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8), literalCheck bs start e text = none →
      ∀ (k : Nat) (b : UInt8), k < text.length → text[k]? = some b →
        bs[start + e + k]? = some b := by
  intro e text
  induction text generalizing e with
  | nil =>
      intro _ k b hk _
      exact absurd hk (by simp)
  | cons x t ih =>
      intro h k b hk htext
      simp only [literalCheck] at h
      split at h
      · rename_i opt c heq
        by_cases hc : c = x
        · rw [if_pos hc] at h
          cases k with
          | zero =>
              rw [List.getElem?_cons_zero] at htext
              have hbx : x = b := Option.some.inj htext
              simpa [Nat.add_zero, heq, hc, hbx]
          | succ k =>
              rw [List.getElem?_cons_succ] at htext
              have hk' : k < t.length := by simpa using hk
              have harith : start + e + (k + 1) = start + (e + 1) + k := by omega
              rw [harith]
              exact ih (e + 1) h k b hk' htext
        · rw [if_neg hc] at h
          exact absurd h (by simp)
      · simp at h

/-- The reverse: byte-wise agreement makes the prefix test succeed. -/
theorem literalCheck_none_of_getElem? (bs : Bytes) (start : Nat) :
    ∀ (e : Nat) (text : List UInt8),
      (∀ (k : Nat) (b : UInt8), k < text.length → text[k]? = some b →
        bs[start + e + k]? = some b) →
      literalCheck bs start e text = none := by
  intro e text
  induction text generalizing e with
  | nil => intro _; rfl
  | cons x t ih =>
      intro h
      simp only [literalCheck]
      have h0 : bs[start + e]? = some x := by
        have := h 0 x (by simp) rfl
        simpa using this
      rw [h0]
      simp only
      rw [if_pos trivial]
      apply ih (e + 1)
      intro k b hk htext
      have hk' : k + 1 < (x :: t).length := by simpa using hk
      have htext' : (x :: t)[k + 1]? = some b := by
        rw [List.getElem?_cons_succ]
        exact htext
      have := h (k + 1) b hk' htext'
      rw [show start + e + (k + 1) = start + (e + 1) + k by omega] at this
      exact this

/-- A list lemma: the first `n` bytes are `x` when `x`'s bytes are matched. -/
theorem list_take_eq_of_getElem? {l x : List UInt8} {n : Nat}
    (hlen : x.length = n)
    (h : ∀ (k : Nat) (b : UInt8), k < n → x[k]? = some b → l[k]? = some b) :
    l.take n = x := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_take]
  by_cases hk : k < n
  · rw [if_pos hk]
    cases hx : x[k]? with
    | none =>
        exfalso
        have hle : x.length ≤ k := List.getElem?_eq_none_iff.mp hx
        omega
    | some b => exact h k b hk hx
  · rw [if_neg hk]
    have hle : x.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle]

/-- The prefix test succeeds exactly when the pattern is a prefix. -/
theorem literalCheck_none_iff_hasPrefix (bs : Bytes) (start : Nat) (text : List UInt8) :
    literalCheck bs start 0 text = none ↔ HasPrefix bs start (ByteString.literal text) := by
  constructor
  · intro h
    unfold HasPrefix
    apply ByteString.eq_of_data_toList_eq
    simp only [ByteString.data_toList_take, ByteString.data_toList_drop,
      ByteString.data_toList_literal, ByteString.size_literal, ByteString.length_eq_size]
    apply list_take_eq_of_getElem? (x := text) (n := text.length) rfl
    intro k b hk htext
    have h1 : bs[start + 0 + k]? = some b :=
      literalCheck_none_getElem? bs start 0 text h k b hk htext
    have h2 : bs[start + k]? = some b := by simpa using h1
    rw [List.getElem?_drop]
    simpa [ByteString.getElem?_eq_data, Array.getElem?_toList] using h2
  · intro h
    apply literalCheck_none_of_getElem? bs start 0 text
    intro k b hk htext
    have hh : (bs.drop start).take text.length = ByteString.literal text := by
      unfold HasPrefix at h
      simpa using h
    have hdrop : (bs.drop start)[k]? = some b := by
      have ht := ByteString.getElem?_take (bs := bs.drop start) (n := text.length) (i := k)
      have hl : ((bs.drop start).take text.length)[k]? = (ByteString.literal text)[k]? := by
        rw [hh]
      rw [hl, ByteString.getElem?_literal, if_pos hk] at ht
      rw [htext] at ht
      exact ht.symm
    rw [ByteString.getElem?_drop] at hdrop
    simpa using hdrop

/-- The head byte of a literal prefix. -/
theorem number_hasPrefix_head_lit {bs : Bytes} {i : Nat} {b : UInt8} {l : List UInt8}
    (h : HasPrefix bs i (ByteString.literal (b :: l))) : bs[i]? = some b := by
  rw [ByteString.literal_cons] at h
  unfold HasPrefix at h
  have h1 : ByteString.head? ((bs.drop i).take (b +: ByteString.literal l).length) = some b := by
    rw [h]
    exact ByteString.head?_cons b (ByteString.literal l)
  rw [ByteString.head?_take] at h1
  simp only [ByteString.length_cons] at h1
  rw [if_neg (by omega)] at h1
  rwa [ByteString.head?_drop] at h1

/-! ## `literalWord` and `literalAt` -/

/-- A successful literal word scan has the prefix, the stated value, and the
token-run boundary at its end. -/
theorem literalWord_done {bs : Bytes} {start : Nat} {text : List UInt8} {v : Value}
    {hne : text ≠ []} {p : Parsed start}
    (h : literalWord bs start text v hne = .done p) :
    p.value = v ∧ p.next = start + text.length ∧
      literalCheck bs start 0 text = none ∧
      (bs[start + text.length]? = none ∨
        ∃ c : UInt8, bs[start + text.length]? = some c ∧ isRunEnd c = true) := by
  unfold literalWord at h
  cases hck : literalCheck bs start 0 text with
  | some off =>
      simp only [hck] at h
      simp at h
  | none =>
      simp only [hck] at h
      cases hb : bs[start + text.length]? with
      | none =>
          simp only [hb] at h
          simp at h
          cases h
          exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
      | some c =>
          simp only [hb] at h
          cases hr : isRunEnd c with
          | false =>
              simp only [hr] at h
              simp at h
          | true =>
              simp only [hr] at h
              simp at h
              cases h
              exact ⟨rfl, rfl, rfl, Or.inr ⟨c, rfl, hr⟩⟩

/-- The construction direction: a matching prefix and a token-run boundary make
the scan succeed. -/
theorem literalWord_accept {bs : Bytes} {start : Nat} {text : List UInt8} {v : Value}
    {hne : text ≠ []} (hck : literalCheck bs start 0 text = none)
    (hend : bs[start + text.length]? = none ∨
      ∃ c : UInt8, bs[start + text.length]? = some c ∧ isRunEnd c = true) :
    ∃ p : Parsed start, literalWord bs start text v hne = .done p ∧
      p.value = v ∧ p.next = start + text.length := by
  have hpos : 0 < text.length := by
    cases text with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  refine ⟨⟨v, start + text.length, by omega⟩, ?_, rfl, rfl⟩
  unfold literalWord
  rw [hck]
  simp only []
  cases hb : bs[start + text.length]? with
  | none =>
      simp only [hb]
  | some c =>
      cases hr : isRunEnd c with
      | true =>
          simp [hb, hr]
      | false =>
          simp only [hb, hr]
          rcases hend with h | ⟨c', hc', hr'⟩
          · exfalso
            rw [hb] at h
            simp at h
          · exfalso
            rw [hb] at hc'
            have hcc : c = c' := Option.some.inj hc'
            rw [hcc] at hr
            rw [hr] at hr'
            simp at hr'

/-- Literal soundness: a successful scan is the grammar's literal, with the
token-run boundary at its end. -/
theorem literalAt_done {bs : Bytes} {start : Nat} {p : Parsed start}
    (h : literalAt bs start = .done p) :
    ValueAt .strict bs start p.value p.next ∧ NumberStop bs p.next ∧
      (p.value = .bool true ∨ p.value = .bool false ∨ p.value = .null) := by
  unfold literalAt at h
  split at h
  · obtain ⟨hv, hn, hck, hend⟩ := literalWord_done h
    have hpre : HasPrefix bs start (ByteString.literal [0x74, 0x72, 0x75, 0x65]) :=
      (literalCheck_none_iff_hasPrefix bs start _).mp hck
    refine ⟨?_, ?_, Or.inl hv⟩
    · rw [hv, hn]
      exact ValueAt.true hpre
    · rw [hn]
      exact numberStop_of_runEndAt hend
  · obtain ⟨hv, hn, hck, hend⟩ := literalWord_done h
    have hpre : HasPrefix bs start (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]) :=
      (literalCheck_none_iff_hasPrefix bs start _).mp hck
    refine ⟨?_, ?_, Or.inr (Or.inl hv)⟩
    · rw [hv, hn]
      exact ValueAt.false hpre
    · rw [hn]
      exact numberStop_of_runEndAt hend
  · obtain ⟨hv, hn, hck, hend⟩ := literalWord_done h
    have hpre : HasPrefix bs start (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) :=
      (literalCheck_none_iff_hasPrefix bs start _).mp hck
    refine ⟨?_, ?_, Or.inr (Or.inr hv)⟩
    · rw [hv, hn]
      exact ValueAt.null hpre
    · rw [hn]
      exact numberStop_of_runEndAt hend
  · exact absurd h (by simp)

/-- Literal completeness: the grammar's literal, whose token run ends at `j`, is
the scan's result at the same end. -/
theorem literalAt_complete {bs : Bytes} {start : Nat} {v : Value} {j : Nat}
    (h : ValueAt .strict bs start v j)
    (hv : v = .bool true ∨ v = .bool false ∨ v = .null)
    (hend : RunEndAt bs j) :
    ∃ p : Parsed start, literalAt bs start = .done p ∧ p.value = v ∧ p.next = j := by
  rcases hv with rfl | rfl | rfl
  · cases h with
    | true hp =>
        have hck : literalCheck bs start 0 [0x74, 0x72, 0x75, 0x65] = none :=
          (literalCheck_none_iff_hasPrefix bs start _).mpr hp
        have hhead : bs[start]? = some 0x74 := number_hasPrefix_head_lit hp
        obtain ⟨p, hdone, hval, hnext⟩ := literalWord_accept (bs := bs) (start := start)
          (text := [0x74, 0x72, 0x75, 0x65]) (v := .bool true) hck hend
        refine ⟨p, ?_, hval, ?_⟩
        · unfold literalAt
          rw [hhead]
          exact hdone
        · simpa using hnext
  · cases h with
    | false hp =>
        have hck : literalCheck bs start 0 [0x66, 0x61, 0x6C, 0x73, 0x65] = none :=
          (literalCheck_none_iff_hasPrefix bs start _).mpr hp
        have hhead : bs[start]? = some 0x66 := number_hasPrefix_head_lit hp
        obtain ⟨p, hdone, hval, hnext⟩ := literalWord_accept (bs := bs) (start := start)
          (text := [0x66, 0x61, 0x6C, 0x73, 0x65]) (v := .bool false) hck hend
        refine ⟨p, ?_, hval, ?_⟩
        · unfold literalAt
          rw [hhead]
          exact hdone
        · simpa using hnext
  · cases h with
    | null hp =>
        have hck : literalCheck bs start 0 [0x6E, 0x75, 0x6C, 0x6C] = none :=
          (literalCheck_none_iff_hasPrefix bs start _).mpr hp
        have hhead : bs[start]? = some 0x6E := number_hasPrefix_head_lit hp
        obtain ⟨p, hdone, hval, hnext⟩ := literalWord_accept (bs := bs) (start := start)
          (text := [0x6E, 0x75, 0x6C, 0x6C]) (v := .null) hck hend
        refine ⟨p, ?_, hval, ?_⟩
        · unfold literalAt
          rw [hhead]
          exact hdone
        · simpa using hnext

/-! ## Digit-run facts -/

/-- The digit run is no longer than the list it scans. -/
theorem digitRunLen_le_length : ∀ l : List UInt8, digitRunLen l ≤ l.length
  | [] => by simp [digitRunLen]
  | b :: t => by
      have ih := digitRunLen_le_length t
      simp only [digitRunLen]
      split <;> simp only [List.length_cons] <;> omega

/-- The digit run's bytes are digits, and the byte after it is not. -/
theorem digitRunLen_spec (l : List UInt8) :
    (∀ (i : Nat) (b : UInt8), i < digitRunLen l → l[i]? = some b → isDigit b = true) ∧
    (∀ (b : UInt8), l[digitRunLen l]? = some b → isDigit b = false) := by
  induction l with
  | nil =>
      constructor
      · intro i b hi _
        simp [digitRunLen] at hi
      · intro b hb
        simp [digitRunLen] at hb
  | cons x t ih =>
      obtain ⟨ih1, ih2⟩ := ih
      by_cases hx : isDigit x = true
      · have hstep : digitRunLen (x :: t) = digitRunLen t + 1 := by
          simp [digitRunLen, hx]
        constructor
        · intro i b hi hb
          rw [hstep] at hi
          cases i with
          | zero =>
              rw [List.getElem?_cons_zero] at hb
              have hbx : b = x := (Option.some.inj hb).symm
              rw [hbx]
              exact hx
          | succ i =>
              rw [List.getElem?_cons_succ] at hb
              exact ih1 i b (by omega) hb
        · intro b hb
          rw [hstep] at hb
          rw [List.getElem?_cons_succ] at hb
          exact ih2 b hb
      · have hstep : digitRunLen (x :: t) = 0 := by
          simp [digitRunLen, hx]
        constructor
        · intro i b hi _
          rw [hstep] at hi
          omega
        · intro b hb
          rw [hstep] at hb
          rw [List.getElem?_cons_zero] at hb
          have hbx : b = x := (Option.some.inj hb).symm
          rw [hbx]
          simpa using hx

/-- A digit run of the known length: all bytes before `d` are digits and the byte
at `d` is not (or `d` is the list's end). -/
theorem digitRunLen_eq_of_digits_until :
    ∀ (d : Nat) (l : List UInt8), d ≤ l.length →
      (∀ (i : Nat) (b : UInt8), i < d → l[i]? = some b → isDigit b = true) →
      (d = l.length ∨ ∀ (b : UInt8), l[d]? = some b → isDigit b = false) →
      digitRunLen l = d
  | 0, l, _, _, hstop => by
      cases l with
      | nil => rfl
      | cons b t =>
          have hb : isDigit b = false := by
            rcases hstop with h | h
            · simp at h
            · exact h b rfl
          simp [digitRunLen, hb]
  | d + 1, l, hlen, hall, hstop => by
      cases l with
      | nil => simp at hlen
      | cons b t =>
          have hlen' : d ≤ t.length := by
            simp only [List.length_cons] at hlen
            omega
          have hb : isDigit b = true := hall 0 b (by omega) (by rw [List.getElem?_cons_zero])
          have hstep : digitRunLen (b :: t) = digitRunLen t + 1 := by
            simp [digitRunLen, hb]
          have hall' : ∀ (i : Nat) (b' : UInt8), i < d → t[i]? = some b' →
              isDigit b' = true := by
            intro i b' hi hb'
            exact hall (i + 1) b' (by omega) (by
              rw [List.getElem?_cons_succ]
              exact hb')
          have hstop' : d = t.length ∨
              ∀ (b' : UInt8), t[d]? = some b' → isDigit b' = false := by
            rcases hstop with h | h
            · left
              simp only [List.length_cons] at h
              omega
            · right
              intro b' hb'
              exact h b' (by
                rw [List.getElem?_cons_succ]
                exact hb')
          rw [hstep, digitRunLen_eq_of_digits_until d t hlen' hall' hstop']

/-! ## Splitting a `take` -/

/-- A `take` splits at an interior index. -/
theorem take_split (bs : Bytes) {start j m : Nat} (hs : start ≤ j) (hj : j ≤ m) :
    (bs.drop start).take (m - start) =
      (bs.drop start).take (j - start) ++ (bs.drop j).take (m - j) := by
  apply ByteString.eq_of_toList_eq
  simp only [ByteString.toList_append, ByteString.toList_take, ByteString.toList_drop]
  have h1 : j - start + (m - j) = m - start := by omega
  rw [← h1, List.take_add]
  rw [List.drop_drop, Nat.add_sub_of_le hs]

/-- A `take` whose first byte is known splits off that byte. -/
theorem take_drop_succ (bs : Bytes) {i n : Nat} {b : UInt8} (hb : bs[i]? = some b) :
    (bs.drop i).take (n + 1) = b +: (bs.drop (i + 1)).take n := by
  rw [ByteString.drop_eq_getElem_cons hb, ByteString.take_succ_cons]

/-- The head byte of a one-or-more byte `take`. -/
theorem head_of_take_cons {bs : Bytes} {i n : Nat} {b : UInt8} {rest : Bytes}
    (h : (bs.drop i).take n = b +: rest) : bs[i]? = some b := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      rw [ByteString.take_zero] at h
      exact absurd h.symm (ByteString.cons_ne_empty b rest)
    · exact hn
  have h1 : ((bs.drop i).take n)[0]? = some b := by
    rw [h, ByteString.getElem?_cons_zero]
  rw [ByteString.getElem?_take, if_pos hn] at h1
  rw [ByteString.getElem?_drop] at h1
  simpa using h1

/-- The tail of a `take` whose head byte is known. -/
theorem tail_of_take_cons {bs : Bytes} {i n : Nat} {b : UInt8} {rest : Bytes}
    (hb : bs[i]? = some b) (h : (bs.drop i).take (n + 1) = b +: rest) :
    (bs.drop (i + 1)).take n = rest := by
  have h1 := take_drop_succ bs hb (n := n)
  rw [h1] at h
  exact (ByteString.cons_inj.mp h).2

/-! ## The exponent-free number grammar -/

/-- `int [ frac ]`: the shapes `numberFinish` and `numberFinishExp` extend. -/
inductive NumBody0 : Bytes → Prop where
  | plain {ip : Bytes} (h : IntPart ip) : NumBody0 ip
  | frac {ip fs : Bytes} (hi : IntPart ip) (hf : Digits fs) :
      NumBody0 (ip ++ (0x2E +: fs))

/-- `[ minus ] int [ frac ]`: the prefix a scan reaches before any exponent. -/
inductive RfcNumber0 : Bytes → Prop where
  | pos {b : Bytes} (h : NumBody0 b) : RfcNumber0 b
  | neg {b : Bytes} (h : NumBody0 b) : RfcNumber0 (0x2D +: b)

theorem numBody0_to_numBody : ∀ {b : Bytes}, NumBody0 b → NumBody b
  | _, .plain h => NumBody.plain h
  | _, .frac hi hf => NumBody.frac hi hf

theorem rfcNumber0_to_rfcNumber : ∀ {lex : Bytes}, RfcNumber0 lex → RfcNumber lex
  | _, .pos h => RfcNumber.pos (numBody0_to_numBody h)
  | _, .neg h => RfcNumber.neg (numBody0_to_numBody h)

/-- Appending an exponent part to an exponent-free number. -/
theorem rfcNumber0_append_exp {lex es : Bytes} (h : RfcNumber0 lex) (he : ExpPart es) :
    RfcNumber (lex ++ es) := by
  cases h with
  | pos hb =>
      cases hb with
      | plain hi => exact RfcNumber.pos (NumBody.exp hi he)
      | frac hi hf => exact RfcNumber.pos (NumBody.fracExp hi hf he)
  | neg hb =>
      cases hb with
      | plain hi =>
          rw [ByteString.cons_append]
          exact RfcNumber.neg (NumBody.exp hi he)
      | frac hi hf =>
          rw [ByteString.cons_append]
          exact RfcNumber.neg (NumBody.fracExp hi hf he)

/-- The span `[start, j)` is `[minus] int`. -/
def IntSpan (bs : Bytes) (start j : Nat) : Prop :=
  start ≤ j ∧ ∃ (pre ip : Bytes),
    (bs.drop start).take (j - start) = pre ++ ip ∧
      (pre = ByteString.empty ∨ pre = ByteString.literal [0x2D]) ∧ IntPart ip

/-- An `IntSpan` is an exponent-free number. -/
theorem intSpan_rfcNumber0 {bs : Bytes} {start j : Nat} (h : IntSpan bs start j) :
    RfcNumber0 ((bs.drop start).take (j - start)) := by
  obtain ⟨-, pre, ip, htake, hpre, hip⟩ := h
  rw [htake]
  rcases hpre with rfl | rfl
  · rw [ByteString.empty_append]
    exact RfcNumber0.pos (NumBody0.plain hip)
  · rw [ByteString.literal_cons, ByteString.cons_append,
      show ByteString.literal ([] : List UInt8) = ByteString.empty from rfl,
      ByteString.empty_append]
    exact RfcNumber0.neg (NumBody0.plain hip)

/-- Extending an `IntSpan` by a fraction keeps it an exponent-free number. -/
theorem intSpan_frac_rfcNumber0 {bs : Bytes} {start j m : Nat} {fs : Bytes}
    (h : IntSpan bs start j)
    (hspan : (bs.drop start).take (m - start) =
      (bs.drop start).take (j - start) ++ (0x2E +: fs))
    (hf : Digits fs) :
    RfcNumber0 ((bs.drop start).take (m - start)) := by
  obtain ⟨-, pre, ip, htake, hpre, hip⟩ := h
  rw [hspan, htake]
  rcases hpre with rfl | rfl
  · rw [ByteString.empty_append]
    exact RfcNumber0.pos (NumBody0.frac hip hf)
  · rw [ByteString.literal_cons, ByteString.cons_append,
      show ByteString.literal ([] : List UInt8) = ByteString.empty from rfl,
      ByteString.empty_append]
    exact RfcNumber0.neg (NumBody0.frac hip hf)

/-! ## Digits from a digit run -/

theorem allDigitsB_of_getElem? {bs : Bytes} {n : Nat} (hn : n ≤ bs.length)
    (hall : ∀ (i : Nat) (b : UInt8), i < n → bs[i]? = some b → IsDigitB b = true) :
    allDigitsB (bs.take n) = true := by
  induction n generalizing bs with
  | zero =>
      rw [show bs.take 0 = ByteString.empty from ByteString.take_zero bs]
      exact allDigitsB_empty
  | succ n ih =>
      rcases ByteString.eq_empty_or_cons bs with rfl | ⟨a, rest, rfl⟩
      · have htake : (ByteString.empty : Bytes).take (n + 1) = ByteString.empty := rfl
        rw [htake, allDigitsB_empty]
      · rw [ByteString.take_succ_cons, allDigitsB_cons]
        have hhead : IsDigitB a = true :=
          hall 0 a (by omega) (by rw [ByteString.getElem?_cons_zero])
        rw [hhead, Bool.true_and]
        apply ih
        · simp only [ByteString.length_cons] at hn
          omega
        · intro i b hi hb
          exact hall (i + 1) b (by omega) (by
            rw [ByteString.getElem?_cons_succ]
            exact hb)

theorem digits1B_of_getElem? {bs : Bytes} {n : Nat} (hn : n ≤ bs.length) (hpos : 0 < n)
    (hall : ∀ (i : Nat) (b : UInt8), i < n → bs[i]? = some b → IsDigitB b = true) :
    digits1B (bs.take n) = true := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rcases ByteString.eq_empty_or_cons bs with rfl | ⟨a, rest, rfl⟩
  · have htake : (ByteString.empty : Bytes).take (m + 1) = ByteString.empty := rfl
    rw [htake, digits1B_empty]
    simp only [ByteString.length_empty] at hn
    omega
  · rw [ByteString.take_succ_cons, digits1B_cons]
    have hhead : IsDigitB a = true :=
      hall 0 a (by omega) (by rw [ByteString.getElem?_cons_zero])
    rw [hhead, Bool.true_and]
    apply allDigitsB_of_getElem?
    · simp only [ByteString.length_cons] at hn
      omega
    · intro i b hi hb
      exact hall (i + 1) b (by omega) (by
        rw [ByteString.getElem?_cons_succ]
        exact hb)

theorem digitRunLen_pos_of_getElem? {l : List UInt8} {b : UInt8}
    (h : l[0]? = some b) (hd : isDigit b = true) : 0 < digitRunLen l := by
  cases l with
  | nil => simp at h
  | cons x t =>
      rw [List.getElem?_cons_zero] at h
      have hxb : x = b := Option.some.inj h
      subst hxb
      simp [digitRunLen, hd]

/-- The maximal digit run is a `1*DIGIT` lexeme. -/
theorem digits_take_digitRunLen {bs : Bytes} {k : Nat} {b : UInt8}
    (hb : bs[k]? = some b) (hdig : isDigit b = true) :
    Digits ((bs.drop k).take (digitRunLen ((bs.drop k).toList))) := by
  have hlist : ((bs.drop k).toList)[0]? = some b := by
    rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_drop]
    simpa using hb
  have hpos : 0 < digitRunLen ((bs.drop k).toList) :=
    digitRunLen_pos_of_getElem? hlist hdig
  apply digits1B_spec
  apply digits1B_of_getElem? (bs := bs.drop k) (n := digitRunLen ((bs.drop k).toList))
  · have := digitRunLen_le_length ((bs.drop k).toList)
    rwa [ByteString.toList_length] at this
  · exact hpos
  · intro i b' hi hb'
    have hb'' : ((bs.drop k).toList)[i]? = some b' := by
      rwa [ByteString.toList_getElem?_eq_getElem?]
    have := (digitRunLen_spec ((bs.drop k).toList)).1 i b' hi hb''
    rwa [isDigit_eq_IsDigitB] at this

/-- A run of `n - k` digits ending at a token-run boundary is the digit run. -/
theorem digitRunLen_eq_of_digits_take {bs : Bytes} {k n : Nat} {ds : Bytes}
    (hkn : k ≤ n) (hn : n ≤ bs.length)
    (hds : (bs.drop k).take (n - k) = ds)
    (hd : ∀ (i : Nat) (b : UInt8), i < ds.length → ds[i]? = some b → isDigit b = true)
    (hend : RunEndAt bs n) :
    digitRunLen ((bs.drop k).toList) = n - k := by
  have hlen : n - k ≤ ((bs.drop k).toList).length := by
    have hlen' : ((bs.drop k).toList).length = (bs.drop k).length := by
      rw [ByteString.toList_length, ByteString.length_eq_size]
    rw [hlen', ByteString.length_drop]
    omega
  apply digitRunLen_eq_of_digits_until (n - k) ((bs.drop k).toList) hlen
  · intro i b hi hb
    have hb' : (bs.drop k)[i]? = some b := by
      rwa [ByteString.toList_getElem?_eq_getElem?] at hb
    have hds_i : ds[i]? = some b := by
      rw [← hds, ByteString.getElem?_take, if_pos hi]
      exact hb'
    have hdslen : ds.length = n - k := by
      rw [← hds, ByteString.length_take, ByteString.length_drop]
      omega
    exact hd i b (by omega) hds_i
  · rcases Nat.lt_or_ge n bs.length with hlt | hge
    · right
      intro b hb
      have hbn : bs[n]? = some b := by
        have h1 : ((bs.drop k).toList)[n - k]? = some b := hb
        rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_drop,
          Nat.add_sub_of_le hkn] at h1
        exact h1
      rcases hend with hnone | ⟨c, hc, hrun⟩
      · rw [hnone] at hbn
        exact absurd hbn (by simp)
      · rw [hc] at hbn
        have hbc : b = c := (Option.some.inj hbn).symm
        rw [hbc]
        exact isRunEnd_isDigit_false hrun
    · left
      have hne : n = bs.length := by omega
      have hlen' : ((bs.drop k).toList).length = (bs.drop k).length := by
        rw [ByteString.toList_length, ByteString.length_eq_size]
      rw [hlen', ByteString.length_drop, hne]

/-! ## The number scan's stages -/

theorem numberDone_sound {bs : Bytes} {start j : Nat} {h : start < j} {p : Parsed start}
    (hd : numberDone bs start j h = .done p) :
    p.next = j ∧ p.value = .number ((bs.drop start).take (j - start)) ∧
      NumberStop bs j := by
  unfold numberDone at hd
  cases hb : bs[j]? with
  | none =>
      simp only [hb] at hd
      have hstop : NumberStop bs j := by
        intro c rest hrest
        have hhead := congrArg ByteString.head? hrest
        have hjc : bs[j]? = some c := by
          simpa [ByteString.head?_drop, ByteString.head?_cons] using hhead
        rw [hb] at hjc
        exact absurd hjc (by simp)
      cases hd
      exact ⟨rfl, rfl, hstop⟩
  | some b =>
      cases hr : isRunEnd b with
      | false =>
          simp only [hb, hr] at hd
          simp at hd
      | true =>
          simp only [hb, hr] at hd
          have hstop : NumberStop bs j := by
            intro c rest hrest
            have hhead := congrArg ByteString.head? hrest
            have hjc : bs[j]? = some c := by
              simpa [ByteString.head?_drop, ByteString.head?_cons] using hhead
            rw [hb] at hjc
            have hcb : c = b := (Option.some.inj hjc).symm
            rw [hcb]
            exact isRunEnd_numConstituent_false hr
          cases hd
          exact ⟨rfl, rfl, hstop⟩

/-! The exponent stage: a complete exponent-free number followed by an optional
exponent. -/
theorem numberFinishExp_sound {bs : Bytes} {start j : Nat} {h : start < j} {p : Parsed start}
    (hpre : RfcNumber0 ((bs.drop start).take (j - start)))
    (hj : j ≤ bs.length)
    (hd : numberFinishExp bs start j h = .done p) :
    NumberAt bs start p.next ∧
      p.value = .number ((bs.drop start).take (p.next - start)) ∧
      NumberStop bs p.next ∧ p.next ≤ bs.length := by
  unfold numberFinishExp at hd
  cases he : bs[j]? with
  | none =>
      simp only [he] at hd
      obtain ⟨hnext, hval, hstop⟩ := numberDone_sound hd
      exact ⟨⟨by omega, by rw [hnext]; exact rfcNumber0_to_rfcNumber hpre⟩,
        by rw [hnext]; exact hval, by rw [hnext]; exact hstop, by rw [hnext]; exact hj⟩
  | some e =>
      simp only [he] at hd
      by_cases hE : (e = 0x65 ∨ e = 0x45)
      · simp only [if_pos hE] at hd
        try dsimp only at hd
        by_cases hsign : (bs[j + 1]? = some 0x2B ∨ bs[j + 1]? = some 0x2D)
        · simp only [if_pos hsign] at hd
          cases hb : bs[(j + 1) + 1]? with
          | none =>
              simp only [hb] at hd
              simp at hd
          | some b =>
              simp only [hb] at hd
              cases hdig : isDigit b with
              | false =>
                  simp only [hdig] at hd
                  simp at hd
              | true =>
                  obtain ⟨s, hs, hsval⟩ :
                      ∃ s : UInt8, bs[j + 1]? = some s ∧ (s = 0x2B ∨ s = 0x2D) := by
                    rcases hsign with hs1 | hs1
                    · exact ⟨0x2B, hs1, Or.inl rfl⟩
                    · exact ⟨0x2D, hs1, Or.inr rfl⟩
                  simp only [hdig] at hd
                  obtain ⟨hnext, hval, hstop⟩ := numberDone_sound hd
                  have hdigits : Digits ((bs.drop ((j + 1) + 1)).take
                      (digitRunLen ((bs.drop ((j + 1) + 1)).toList))) :=
                    digits_take_digitRunLen hb hdig
                  have hsgn : (s +: ByteString.empty) = ByteString.empty ∨
                      (s +: ByteString.empty) = 0x2B +: ByteString.empty ∨
                      (s +: ByteString.empty) = 0x2D +: ByteString.empty := by
                    rcases hsval with rfl | rfl
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr rfl)
                  have hexp : ExpPart (e +: (s +: (bs.drop ((j + 1) + 1)).take
                      (digitRunLen ((bs.drop ((j + 1) + 1)).toList)))) := by
                    have hmk := ExpPart.mk (e := e) (sign := s +: ByteString.empty)
                      (ds := (bs.drop ((j + 1) + 1)).take
                        (digitRunLen ((bs.drop ((j + 1) + 1)).toList))) hE hsgn hdigits
                    simpa [ByteString.cons_append, ByteString.empty_append] using hmk
                  have h1 : (bs.drop start).take ((((j + 1) + 1) +
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - start) =
                      (bs.drop start).take (j - start) ++
                        (bs.drop j).take ((((j + 1) + 1) +
                          digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - j) :=
                    take_split bs (by omega) (by omega)
                  have h2 : (bs.drop j).take ((((j + 1) + 1) +
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - j) =
                      e +: (bs.drop (j + 1)).take ((((j + 1) + 1) +
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - (j + 1)) := by
                    have := take_drop_succ bs he (n := (((j + 1) + 1) +
                      digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - (j + 1))
                    rwa [show ((((j + 1) + 1) +
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - (j + 1)) + 1 =
                      (((j + 1) + 1) + digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - j
                      by omega] at this
                  have h3 : (bs.drop (j + 1)).take ((((j + 1) + 1) +
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - (j + 1)) =
                      s +: (bs.drop ((j + 1) + 1)).take
                        (digitRunLen ((bs.drop ((j + 1) + 1)).toList)) := by
                    have := take_drop_succ bs hs (n := (((j + 1) + 1) +
                      digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - ((j + 1) + 1))
                    rwa [show ((((j + 1) + 1) +
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - ((j + 1) + 1)) + 1 =
                      (((j + 1) + 1) + digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - (j + 1)
                      by omega,
                      show (((j + 1) + 1) + digitRunLen ((bs.drop ((j + 1) + 1)).toList)) -
                        ((j + 1) + 1) =
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList) by omega] at this
                  have hspan : (bs.drop start).take ((((j + 1) + 1) +
                        digitRunLen ((bs.drop ((j + 1) + 1)).toList)) - start) =
                      (bs.drop start).take (j - start) ++
                        (e +: (s +: (bs.drop ((j + 1) + 1)).take
                          (digitRunLen ((bs.drop ((j + 1) + 1)).toList)))) := by
                    rw [h1, h2, h3]
                  rw [hnext]
                  refine ⟨⟨by omega, ?_⟩, hval, hstop, ?_⟩
                  · rw [hspan]
                    exact rfcNumber0_append_exp hpre hexp
                  · have hlt : (j + 1) + 1 < bs.length := length_gt_of_get? hb
                    have hdrl : digitRunLen ((bs.drop ((j + 1) + 1)).toList) ≤
                        bs.length - ((j + 1) + 1) := by
                      have hlen' : ((bs.drop ((j + 1) + 1)).toList).length =
                          (bs.drop ((j + 1) + 1)).length := by
                        rw [ByteString.toList_length, ByteString.length_eq_size]
                      have := digitRunLen_le_length ((bs.drop ((j + 1) + 1)).toList)
                      rw [hlen', ByteString.length_drop] at this
                      exact this
                    omega
        · simp only [if_neg hsign] at hd
          cases hb : bs[j + 1]? with
          | none =>
              simp only [hb] at hd
              simp at hd
          | some b =>
              simp only [hb] at hd
              cases hdig : isDigit b with
              | false =>
                  simp only [hdig] at hd
                  simp at hd
              | true =>
                  simp only [hdig] at hd
                  obtain ⟨hnext, hval, hstop⟩ := numberDone_sound hd
                  have hdigits : Digits ((bs.drop (j + 1)).take
                      (digitRunLen ((bs.drop (j + 1)).toList))) :=
                    digits_take_digitRunLen hb hdig
                  have hexp : ExpPart (e +: (ByteString.empty ++ (bs.drop (j + 1)).take
                      (digitRunLen ((bs.drop (j + 1)).toList)))) :=
                    ExpPart.mk (e := e) (sign := ByteString.empty)
                      (ds := (bs.drop (j + 1)).take
                        (digitRunLen ((bs.drop (j + 1)).toList))) hE (Or.inl rfl) hdigits
                  have h1 : (bs.drop start).take (((j + 1) +
                        digitRunLen ((bs.drop (j + 1)).toList)) - start) =
                      (bs.drop start).take (j - start) ++
                        (bs.drop j).take (((j + 1) +
                          digitRunLen ((bs.drop (j + 1)).toList)) - j) :=
                    take_split bs (by omega) (by omega)
                  have h2 : (bs.drop j).take (((j + 1) +
                        digitRunLen ((bs.drop (j + 1)).toList)) - j) =
                      e +: (bs.drop (j + 1)).take (((j + 1) +
                        digitRunLen ((bs.drop (j + 1)).toList)) - (j + 1)) := by
                    have := take_drop_succ bs he (n := ((j + 1) +
                      digitRunLen ((bs.drop (j + 1)).toList)) - (j + 1))
                    rwa [show (((j + 1) + digitRunLen ((bs.drop (j + 1)).toList)) -
                        (j + 1)) + 1 =
                      ((j + 1) + digitRunLen ((bs.drop (j + 1)).toList)) - j by omega] at this
                  have hspan : (bs.drop start).take (((j + 1) +
                        digitRunLen ((bs.drop (j + 1)).toList)) - start) =
                      (bs.drop start).take (j - start) ++
                        (e +: (ByteString.empty ++ (bs.drop (j + 1)).take
                          (digitRunLen ((bs.drop (j + 1)).toList)))) := by
                    rw [h1, h2, Nat.add_sub_cancel_left, ByteString.empty_append]
                  rw [hnext]
                  refine ⟨⟨by omega, ?_⟩, hval, hstop, ?_⟩
                  · rw [hspan]
                    exact rfcNumber0_append_exp hpre hexp
                  · have hlt : j + 1 < bs.length := length_gt_of_get? hb
                    have hdrl : digitRunLen ((bs.drop (j + 1)).toList) ≤
                        bs.length - (j + 1) := by
                      have hlen' : ((bs.drop (j + 1)).toList).length =
                          (bs.drop (j + 1)).length := by
                        rw [ByteString.toList_length, ByteString.length_eq_size]
                      have := digitRunLen_le_length ((bs.drop (j + 1)).toList)
                      rw [hlen', ByteString.length_drop] at this
                      exact this
                    omega
      · simp only [if_neg hE] at hd
        obtain ⟨hnext, hval, hstop⟩ := numberDone_sound hd
        exact ⟨⟨by omega, by rw [hnext]; exact rfcNumber0_to_rfcNumber hpre⟩,
          by rw [hnext]; exact hval, by rw [hnext]; exact hstop, by rw [hnext]; exact hj⟩

/-! The fraction stage: `[minus] int` followed by an optional fraction. -/
theorem numberFinish_sound {bs : Bytes} {start j : Nat} {h : start < j} {p : Parsed start}
    (hpre : IntSpan bs start j) (hj : j ≤ bs.length)
    (hd : numberFinish bs start j h = .done p) :
    NumberAt bs start p.next ∧
      p.value = .number ((bs.drop start).take (p.next - start)) ∧
      NumberStop bs p.next ∧ p.next ≤ bs.length := by
  unfold numberFinish at hd
  cases hb : bs[j]? with
  | none =>
      simp only [hb] at hd
      exact numberFinishExp_sound (intSpan_rfcNumber0 hpre) hj hd
  | some b =>
      by_cases hdot : b = 0x2E
      · subst hdot
        simp only [hb] at hd
        cases hk : bs[j + 1]? with
        | none =>
            simp only [hk] at hd
            simp at hd
        | some c =>
            simp only [hk] at hd
            cases hc : isDigit c with
            | false =>
                simp only [hc] at hd
                simp at hd
            | true =>
                simp only [hc] at hd
                have hdigits : Digits ((bs.drop (j + 1)).take
                    (digitRunLen ((bs.drop (j + 1)).toList))) :=
                  digits_take_digitRunLen hk hc
                have h1 : (bs.drop start).take (((j + 1) +
                      digitRunLen ((bs.drop (j + 1)).toList)) - start) =
                    (bs.drop start).take (j - start) ++
                      (bs.drop j).take (((j + 1) +
                        digitRunLen ((bs.drop (j + 1)).toList)) - j) :=
                  take_split bs (by omega) (by omega)
                have h2 : (bs.drop j).take (((j + 1) +
                      digitRunLen ((bs.drop (j + 1)).toList)) - j) =
                    0x2E +: (bs.drop (j + 1)).take
                      (digitRunLen ((bs.drop (j + 1)).toList)) := by
                  have := take_drop_succ bs hb (n := digitRunLen ((bs.drop (j + 1)).toList))
                  rwa [show digitRunLen ((bs.drop (j + 1)).toList) + 1 =
                    ((j + 1) + digitRunLen ((bs.drop (j + 1)).toList)) - j by omega] at this
                have hspan : (bs.drop start).take (((j + 1) +
                      digitRunLen ((bs.drop (j + 1)).toList)) - start) =
                    (bs.drop start).take (j - start) ++
                      (0x2E +: (bs.drop (j + 1)).take
                        (digitRunLen ((bs.drop (j + 1)).toList))) := by
                  rw [h1, h2]
                have hfrac : RfcNumber0 ((bs.drop start).take (((j + 1) +
                      digitRunLen ((bs.drop (j + 1)).toList)) - start)) :=
                  intSpan_frac_rfcNumber0 hpre hspan hdigits
                refine numberFinishExp_sound hfrac ?_ hd
                have hlt : j + 1 < bs.length := length_gt_of_get? hk
                have hlen' : ((bs.drop (j + 1)).toList).length = (bs.drop (j + 1)).length := by
                  rw [ByteString.toList_length, ByteString.length_eq_size]
                have hdrl : digitRunLen ((bs.drop (j + 1)).toList) ≤ bs.length - (j + 1) := by
                  have := digitRunLen_le_length ((bs.drop (j + 1)).toList)
                  rw [hlen', ByteString.length_drop] at this
                  exact this
                omega
      · split at hd
        · simp_all
        · exact numberFinishExp_sound (intSpan_rfcNumber0 hpre) hj hd

/-! The first-byte stage: the optional minus, then `int`. -/
theorem numberFirst_sound {bs : Bytes} {start j0 : Nat} {c0 : UInt8}
    {hsome : bs[j0]? = some c0} {hj : start ≤ j0} {p : Parsed start}
    (hpre : (bs.drop start).take (j0 - start) = ByteString.empty ∨
            (bs.drop start).take (j0 - start) = ByteString.literal [0x2D])
    (hd : numberFirst bs start j0 c0 hsome hj = .done p) :
    NumberAt bs start p.next ∧
      p.value = .number ((bs.drop start).take (p.next - start)) ∧
      NumberStop bs p.next ∧ p.next ≤ bs.length := by
  unfold numberFirst at hd
  by_cases h30 : c0 = 0x30
  · simp only [if_pos h30] at hd
    have htake1 : (bs.drop j0).take 1 = 0x30 +: ByteString.empty := by
      have := take_drop_succ bs hsome (n := 0)
      rw [h30] at this
      simpa [ByteString.take_zero] using this
    have hsplit := take_split bs (start := start) (j := j0) (m := j0 + 1)
      (by omega) (by omega)
    have hpre' : IntSpan bs start (j0 + 1) := by
      refine ⟨by omega, (bs.drop start).take (j0 - start), 0x30 +: ByteString.empty,
        ?_, hpre, ?_⟩
      · rw [hsplit, show j0 + 1 - j0 = 1 by omega, htake1]
      · exact IntPart.zero
    exact numberFinish_sound hpre' (by have := length_gt_of_get? hsome; omega) hd
  · simp only [if_neg h30] at hd
    by_cases hle : (0x31 ≤ c0 ∧ c0 ≤ 0x39)
    · simp only [dif_pos hle] at hd
      have hdig0 : isDigit c0 = true := by
        have h30' : (0x30 : UInt8) ≤ c0 := by
          have h49 : 49 ≤ c0.toNat :=
            (UInt8.ofNat_le_iff (n := c0) (m := 49) (by decide)).mp hle.1
          have h48 : 48 ≤ c0.toNat := by omega
          exact (UInt8.ofNat_le_iff (n := c0) (m := 48) (by decide)).mpr h48
        simp [isDigit, h30', hle.2]
      have hlist0 : ((bs.drop j0).toList)[0]? = some c0 := by
        rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_drop]
        simpa using hsome
      have hpos : 0 < digitRunLen ((bs.drop j0).toList) :=
        digitRunLen_pos_of_getElem? hlist0 hdig0
      have htakeD : (bs.drop j0).take (digitRunLen ((bs.drop j0).toList)) =
          c0 +: (bs.drop (j0 + 1)).take (digitRunLen ((bs.drop j0).toList) - 1) := by
        have := take_drop_succ bs hsome (n := digitRunLen ((bs.drop j0).toList) - 1)
        rwa [show digitRunLen ((bs.drop j0).toList) - 1 + 1 =
          digitRunLen ((bs.drop j0).toList) by omega] at this
      have hdigits0 : Digits0 ((bs.drop (j0 + 1)).take
          (digitRunLen ((bs.drop j0).toList) - 1)) := by
        rcases Nat.lt_or_ge (digitRunLen ((bs.drop j0).toList)) 2 with h2 | h2
        · have hd1 : digitRunLen ((bs.drop j0).toList) = 1 := by omega
          rw [hd1]
          exact Digits0.nil
        · have hn : digitRunLen ((bs.drop j0).toList) - 1 ≤
              (bs.drop (j0 + 1)).length := by
            rw [ByteString.length_drop]
            have hlen' : ((bs.drop j0).toList).length = (bs.drop j0).length := by
              rw [ByteString.toList_length, ByteString.length_eq_size]
            have := digitRunLen_le_length ((bs.drop j0).toList)
            rw [hlen', ByteString.length_drop] at this
            omega
          have hpos' : 0 < digitRunLen ((bs.drop j0).toList) - 1 := by omega
          have hall : ∀ (i : Nat) (b : UInt8),
              i < digitRunLen ((bs.drop j0).toList) - 1 →
                (bs.drop (j0 + 1))[i]? = some b → IsDigitB b = true := by
            intro i b hi hb
            have hb' : bs[(j0 + 1) + i]? = some b := by
              rwa [ByteString.getElem?_drop] at hb
            have hb'' : bs[j0 + (i + 1)]? = some b := by
              rwa [show j0 + (i + 1) = (j0 + 1) + i by omega]
            have hli : ((bs.drop j0).toList)[i + 1]? = some b := by
              rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_drop]
              exact hb''
            have := (digitRunLen_spec ((bs.drop j0).toList)).1 (i + 1) b (by omega) hli
            rwa [isDigit_eq_IsDigitB] at this
          exact digits0_of_digits (digits1B_spec
            (digits1B_of_getElem? (bs := bs.drop (j0 + 1))
              (n := digitRunLen ((bs.drop j0).toList) - 1) hn hpos' hall))
      have hsplit := take_split bs (start := start) (j := j0)
        (m := j0 + digitRunLen ((bs.drop j0).toList)) (by omega) (by omega)
      have hpre' : IntSpan bs start (j0 + digitRunLen ((bs.drop j0).toList)) := by
        refine ⟨by omega, (bs.drop start).take (j0 - start),
          c0 +: (bs.drop (j0 + 1)).take (digitRunLen ((bs.drop j0).toList) - 1),
          ?_, hpre, ?_⟩
        · rw [hsplit, show j0 + digitRunLen ((bs.drop j0).toList) - j0 =
              digitRunLen ((bs.drop j0).toList) by omega, htakeD]
        · exact IntPart.lead hle.1 hle.2 hdigits0
      refine numberFinish_sound hpre' ?_ hd
      have hlt : j0 < bs.length := length_gt_of_get? hsome
      have hlen' : ((bs.drop j0).toList).length = (bs.drop j0).length := by
        rw [ByteString.toList_length, ByteString.length_eq_size]
      have hdrl : digitRunLen ((bs.drop j0).toList) ≤ bs.length - j0 := by
        have := digitRunLen_le_length ((bs.drop j0).toList)
        rw [hlen', ByteString.length_drop] at this
        exact this
      omega
    · simp only [dif_neg hle] at hd
      cases hd

/-- Number soundness: a successful scan is the grammar's number, with the fused
lexeme and the token-run boundary at its end. -/
theorem numberAt_done {bs : Bytes} {start : Nat} {p : Parsed start}
    (hd : numberAt bs start = .done p) :
    ValueAt .strict bs start p.value p.next ∧
      p.value = .number ((bs.drop start).take (p.next - start)) ∧
      NumberStop bs p.next := by
  unfold numberAt at hd
  split at hd
  · rename_i hneg
    split at hd
    · simp at hd
    · rename_i hsome
      have hpre : (bs.drop start).take (start + 1 - start) = ByteString.empty ∨
          (bs.drop start).take (start + 1 - start) = ByteString.literal [0x2D] := by
        right
        have := take_drop_succ bs hneg (n := 0)
        rw [show start + 1 - start = 0 + 1 by omega]
        simpa [ByteString.take_zero, ByteString.literal_cons, ByteString.empty] using this
      obtain ⟨hnat, hval, hstop, _⟩ := numberFirst_sound (bs := bs) (start := start)
        (j0 := start + 1) (c0 := _) (hsome := hsome) (hj := by omega) hpre hd
      exact ⟨by rw [hval]; exact ValueAt.number hnat, hval, hstop⟩
  · split at hd
    · simp at hd
    · rename_i hsome
      have hpre : (bs.drop start).take (start - start) = ByteString.empty ∨
          (bs.drop start).take (start - start) = ByteString.literal [0x2D] := by
        left
        rw [Nat.sub_self]
        exact ByteString.take_zero (bs.drop start)
      obtain ⟨hnat, hval, hstop, _⟩ := numberFirst_sound (bs := bs) (start := start)
        (j0 := start) (c0 := _) (hsome := hsome) (hj := Nat.le_refl start) hpre hd
      exact ⟨by rw [hval]; exact ValueAt.number hnat, hval, hstop⟩

/-- A successful number scan never runs past the input. -/
theorem numberAt_done_le {bs : Bytes} {start : Nat} {p : Parsed start}
    (hd : numberAt bs start = .done p) : p.next ≤ bs.length := by
  unfold numberAt at hd
  split at hd
  · rename_i hneg
    split at hd
    · simp at hd
    · rename_i hsome
      have hpre : (bs.drop start).take (start + 1 - start) = ByteString.empty ∨
          (bs.drop start).take (start + 1 - start) = ByteString.literal [0x2D] := by
        right
        have := take_drop_succ bs hneg (n := 0)
        rw [show start + 1 - start = 0 + 1 by omega]
        simpa [ByteString.take_zero, ByteString.literal_cons, ByteString.empty] using this
      obtain ⟨_, _, _, hle⟩ := numberFirst_sound (bs := bs) (start := start)
        (j0 := start + 1) (c0 := _) (hsome := hsome) (hj := by omega) hpre hd
      exact hle
  · split at hd
    · simp at hd
    · rename_i hsome
      have hpre : (bs.drop start).take (start - start) = ByteString.empty ∨
          (bs.drop start).take (start - start) = ByteString.literal [0x2D] := by
        left
        rw [Nat.sub_self]
        exact ByteString.take_zero (bs.drop start)
      obtain ⟨_, _, _, hle⟩ := numberFirst_sound (bs := bs) (start := start)
        (j0 := start) (c0 := _) (hsome := hsome) (hj := Nat.le_refl start) hpre hd
      exact hle

/-! ## Number completeness -/

/-- A token-run end is not the fraction point. -/
theorem isRunEnd_ne_dot {b : UInt8} (h : isRunEnd b = true) : b ≠ 0x2E := by
  simp only [isRunEnd, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- A token-run end is not the exponent marker. -/
theorem isRunEnd_ne_eE {b : UInt8} (h : isRunEnd b = true) :
    b ≠ 0x65 ∧ b ≠ 0x45 := by
  have h1 : b ≠ 0x65 := by
    have h2 := h
    simp only [isRunEnd, Bool.or_eq_true, beq_iff_eq, or_assoc] at h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  refine ⟨h1, ?_⟩
  have h2 := h
  simp only [isRunEnd, Bool.or_eq_true, beq_iff_eq, or_assoc] at h2
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Every byte of a `1*DIGIT` lexeme is a digit, read positionally. -/
theorem digits_getElem? {ds : Bytes} (h : Digits ds) :
    ∀ (i : Nat) (b : UInt8), i < ds.length → ds[i]? = some b → isDigit b = true := by
  intro i b hi hb
  have hmem : ds[i] ∈ ds := ByteString.getElem_mem hi
  have hval : ds[i] = b := by
    have h1 : ds[i]? = some ds[i] := ByteString.getElem?_eq_getElem hi
    rw [h1] at hb
    exact Option.some.inj hb
  rw [← hval, isDigit_eq_IsDigitB]
  exact digits_all h _ hmem

/-- The suffix after an `int`: empty or an exponent. -/
def ExpSuffix (bs : Bytes) (j n : Nat) : Prop :=
  (bs.drop j).take (n - j) = ByteString.empty ∨
  ∃ es : Bytes, ExpPart es ∧ (bs.drop j).take (n - j) = es

/-- The exponent stage: an exponent-free number followed by an optional
exponent is scanned to its end. -/
theorem numberDone_complete {bs : Bytes} {start j : Nat} (h : start < j)
    (hend : RunEndAt bs j) :
    ∃ p : Parsed start, numberDone bs start j h = .done p ∧
      p.value = .number ((bs.drop start).take (j - start)) ∧ p.next = j := by
  unfold numberDone
  cases hb : bs[j]? with
  | none =>
      simp only [hb]
      exact ⟨⟨.number ((bs.drop start).take (j - start)), j, h⟩, rfl, rfl, rfl⟩
  | some b =>
      rcases hend with hnone | ⟨c, hc, hrun⟩
      · rw [hb] at hnone
        exact absurd hnone (by simp)
      · rw [hb] at hc
        have hbc : b = c := Option.some.inj hc
        subst hbc
        simp only [hb, if_pos hrun]
        exact ⟨⟨.number ((bs.drop start).take (j - start)), j, h⟩, rfl, rfl, rfl⟩


/-! ## The shapes read back from the grammar -/

theorem digit_of_bounds {c : UInt8} (h1 : 0x31 ≤ c) (h2 : c ≤ 0x39) :
    isDigit c = true := by
  have h30 : (0x30 : UInt8) ≤ c := by
    rw [UInt8.le_iff_toNat_le]
    show 48 ≤ c.toNat
    have h1' : 49 ≤ c.toNat := by
      rw [UInt8.le_iff_toNat_le] at h1
      simpa using h1
    omega
  simp [isDigit, h30, h2]

theorem isDigit_ne_plus {b : UInt8} (h : isDigit b = true) : b ≠ 0x2B := by
  intro hb
  rw [hb] at h
  exact absurd h (by decide)

theorem isDigit_ne_minus {b : UInt8} (h : isDigit b = true) : b ≠ 0x2D := by
  intro hb
  rw [hb] at h
  exact absurd h (by decide)

theorem isDigit_dot : isDigit 0x2E = false := by decide
theorem isDigit_lower_e : isDigit 0x65 = false := by decide
theorem isDigit_upper_E : isDigit 0x45 = false := by decide

theorem digits0_getElem? {ds : Bytes} (h : Digits0 ds) :
    ∀ (i : Nat) (b : UInt8), i < ds.length → ds[i]? = some b → isDigit b = true := by
  intro i b hi hb
  have hmem : ds[i] ∈ ds := ByteString.getElem_mem hi
  have hval : ds[i] = b := by
    have h1 : ds[i]? = some ds[i] := ByteString.getElem?_eq_getElem hi
    rw [h1] at hb
    exact Option.some.inj hb
  rw [← hval, isDigit_eq_IsDigitB]
  exact digits0_all h _ hmem

theorem intPart_shape {ip : Bytes} (h : IntPart ip) :
    ip = 0x30 +: ByteString.empty ∨
      ∃ (c : UInt8) (rest : Bytes), 0x31 ≤ c ∧ c ≤ 0x39 ∧ Digits0 rest ∧
        ip = c +: rest := by
  cases h with
  | zero => exact Or.inl rfl
  | lead h1 h2 hr => exact Or.inr ⟨_, _, h1, h2, hr, rfl⟩

theorem intPart_getElem? {ip : Bytes} (h : IntPart ip) :
    ∀ (i : Nat) (b : UInt8), i < ip.length → ip[i]? = some b → isDigit b = true := by
  intro i b hi hb
  rcases intPart_shape h with hz | ⟨c, rest, h1, h2, hr, hrest⟩
  · rw [hz] at hi
    simp only [ByteString.length_cons, ByteString.length_empty] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hz, ByteString.getElem?_cons_zero] at hb
    have hb0 : b = 0x30 := (Option.some.inj hb).symm
    rw [hb0]
    decide
  · rw [hrest] at hi
    rw [ByteString.length_cons] at hi
    cases i with
    | zero =>
        rw [hrest, ByteString.getElem?_cons_zero] at hb
        have hb0 : b = c := (Option.some.inj hb).symm
        rw [hb0]
        exact digit_of_bounds h1 h2
    | succ i =>
        rw [hrest, ByteString.getElem?_cons_succ] at hb
        exact digits0_getElem? hr i b (by omega) hb

theorem digits_length_pos {ds : Bytes} (h : Digits ds) : 0 < ds.length := by
  cases h with
  | one hb => rw [ByteString.length_cons, ByteString.length_empty]; omega
  | more hb hr => rw [ByteString.length_cons]; omega

theorem number_intPart_length_pos {ip : Bytes} (h : IntPart ip) : 0 < ip.length := by
  rcases intPart_shape h with hz | ⟨c, rest, h1, h2, hr, hrest⟩
  · rw [hz, ByteString.length_cons, ByteString.length_empty]; omega
  · rw [hrest, ByteString.length_cons]; omega

theorem tail_of_take_cons' {bs : Bytes} {i n : Nat} {b : UInt8} {rest : Bytes}
    (hn : 0 < n) (hb : bs[i]? = some b)
    (h : (bs.drop i).take n = b +: rest) :
    (bs.drop (i + 1)).take (n - 1) = rest := by
  have hn' : n = (n - 1) + 1 := by omega
  rw [hn'] at h
  exact tail_of_take_cons hb h

theorem numBody_shape {body : Bytes} (h : NumBody body) :
    (∃ ip : Bytes, IntPart ip ∧ body = ip) ∨
    (∃ (ip fs : Bytes), IntPart ip ∧ Digits fs ∧ body = ip ++ (0x2E +: fs)) ∨
    (∃ (ip es : Bytes), IntPart ip ∧ ExpPart es ∧ body = ip ++ es) ∨
    (∃ (ip fs es : Bytes), IntPart ip ∧ Digits fs ∧ ExpPart es ∧
      body = ip ++ (0x2E +: fs) ++ es) := by
  cases h with
  | plain hip => exact Or.inl ⟨_, hip, rfl⟩
  | frac hip hf => exact Or.inr (Or.inl ⟨_, _, hip, hf, rfl⟩)
  | exp hip he => exact Or.inr (Or.inr (Or.inl ⟨_, _, hip, he, rfl⟩))
  | fracExp hip hf he => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hip, hf, he, rfl⟩))

theorem rfcNumber_shape {lex : Bytes} (h : RfcNumber lex) :
    (∃ body : Bytes, NumBody body ∧ lex = body) ∨
      ∃ body : Bytes, NumBody body ∧ lex = 0x2D +: body := by
  cases h with
  | pos hb => exact Or.inl ⟨_, hb, rfl⟩
  | neg hb => exact Or.inr ⟨_, hb, rfl⟩

theorem expPart_shape {es : Bytes} (h : ExpPart es) :
    ∃ (e : UInt8) (sign ds : Bytes), (e = 0x65 ∨ e = 0x45) ∧
      (sign = ByteString.empty ∨ sign = 0x2B +: ByteString.empty ∨
        sign = 0x2D +: ByteString.empty) ∧
      Digits ds ∧ es = e +: (sign ++ ds) := by
  cases h with
  | mk he hs hd => exact ⟨_, _, _, he, hs, hd, rfl⟩

/-- A `take` that ends exactly at the list's end is empty only at length zero. -/
theorem take_eq_empty_length {bs : Bytes} {m j : Nat} (hmj : m ≤ j) (hj : j ≤ bs.length)
    (h : (bs.drop m).take (j - m) = ByteString.empty) : m = j := by
  have hle : j - m ≤ (bs.drop m).length := by
    rw [ByteString.length_drop]; omega
  have hlen : ((bs.drop m).take (j - m)).length = j - m := by
    rw [ByteString.length_take, Nat.min_eq_left hle]
  rw [h, ByteString.length_empty] at hlen
  omega

/-- A `take` that is an append splits at the append's boundary. -/
theorem split_take_append {bs : Bytes} {start j m : Nat} {x y : Bytes}
    (hsm : start ≤ m) (hmj : m ≤ j) (hj : j ≤ bs.length)
    (h : (bs.drop start).take (j - start) = x ++ y)
    (hx : x.length = m - start) :
    (bs.drop start).take (m - start) = x ∧ (bs.drop m).take (j - m) = y := by
  have hlist : (bs.toList.drop start).take (j - start) = x.toList ++ y.toList := by
    have := congrArg (fun z : Bytes => z.toList) h
    simpa only [ByteString.toList_take, ByteString.toList_drop, ByteString.toList_append]
      using this
  have hsplit : (bs.toList.drop start).take (j - start) =
      (bs.toList.drop start).take (m - start) ++
        ((bs.toList.drop start).drop (m - start)).take (j - start - (m - start)) := by
    have hsum : m - start + (j - start - (m - start)) = j - start := by omega
    rw [← hsum, List.take_add, Nat.add_sub_cancel_left]
  have hmle : m - start ≤ (bs.toList.drop start).length := by
    rw [List.length_drop, ByteString.toList_length, ← ByteString.length_eq_size]
    omega
  have hlenA : ((bs.toList.drop start).take (m - start)).length = x.toList.length := by
    rw [List.length_take, Nat.min_eq_left hmle, ByteString.toList_length,
      ← ByteString.length_eq_size, hx]
  have hcomm : x.toList ++ y.toList =
      ((bs.toList.drop start).take (m - start)) ++
        (((bs.toList.drop start).drop (m - start)).take (j - start - (m - start))) := by
    rw [← hlist, hsplit]
  have hxlist : x.toList = (bs.toList.drop start).take (m - start) := by
    have h1 : (x.toList ++ y.toList).take x.toList.length = x.toList := List.take_left
    have h2 : (((bs.toList.drop start).take (m - start)) ++
        (((bs.toList.drop start).drop (m - start)).take (j - start - (m - start)))).take
          x.toList.length = (bs.toList.drop start).take (m - start) := by
      rw [← hlenA]
      exact List.take_left
    rw [hcomm] at h1
    exact h1.symm.trans h2
  constructor
  · apply ByteString.eq_of_toList_eq
    simp only [ByteString.toList_take, ByteString.toList_drop]
    exact hxlist.symm
  · have hylist : y.toList =
        ((bs.toList.drop start).drop (m - start)).take (j - start - (m - start)) := by
      have hcomm' : (bs.toList.drop start).take (m - start) ++ y.toList =
          (bs.toList.drop start).take (m - start) ++
            (((bs.toList.drop start).drop (m - start)).take (j - start - (m - start))) := by
        rw [← hcomm, hxlist]
      exact List.append_cancel_left hcomm'
    apply ByteString.eq_of_toList_eq
    simp only [ByteString.toList_take, ByteString.toList_drop]
    rw [hylist]
    simp only [List.drop_drop, Nat.add_sub_of_le hsm]
    rw [show j - start - (m - start) = j - m by omega]

/-- The maximal digit run is the digit span when the byte after it is not a digit. -/
theorem digitRunLen_eq_of_digits_stop {bs : Bytes} {k n : Nat} {ds : Bytes}
    (hkn : k ≤ n) (hn : n ≤ bs.length)
    (hds : (bs.drop k).take (n - k) = ds)
    (hd : ∀ (i : Nat) (b : UInt8), i < ds.length → ds[i]? = some b → isDigit b = true)
    (hstop : n = bs.length ∨ ∃ b : UInt8, bs[n]? = some b ∧ isDigit b = false) :
    digitRunLen ((bs.drop k).toList) = n - k := by
  have hlen : n - k ≤ ((bs.drop k).toList).length := by
    have hdrop := ByteString.length_drop bs k
    rw [ByteString.toList_length, ← ByteString.length_eq_size]
    omega
  apply digitRunLen_eq_of_digits_until (n - k) ((bs.drop k).toList) hlen
  · intro i b hi hb
    have hb' : (bs.drop k)[i]? = some b := by
      rwa [ByteString.toList_getElem?_eq_getElem?] at hb
    have hds_i : ds[i]? = some b := by
      rw [← hds, ByteString.getElem?_take, if_pos hi]
      exact hb'
    have hdslen : ds.length = n - k := by
      have hmin : min (n - k) ((bs.drop k).length) = n - k := by
        apply Nat.min_eq_left
        have hdrop := ByteString.length_drop bs k
        omega
      rw [← hds, ByteString.length_take, hmin]
    exact hd i b (by omega) hds_i
  · rcases hstop with h | ⟨b, hb, hnb⟩
    · left
      have hdrop := ByteString.length_drop bs k
      rw [ByteString.toList_length, ← ByteString.length_eq_size, h]
      omega
    · right
      intro b' hb'
      have hb'' : bs[n]? = some b' := by
        have h1 : ((bs.drop k).toList)[n - k]? = some b' := hb'
        rw [ByteString.toList_getElem?_eq_getElem?, ByteString.getElem?_drop,
          Nat.add_sub_of_le hkn] at h1
        exact h1
      rw [hb] at hb''
      have hbeq : b' = b := (Option.some.inj hb'').symm
      rw [hbeq, hnb]

/-- A token-run end stops a digit run at the end of the input. -/
theorem stop_of_runEndAt {bs : Bytes} {j : Nat} (hj : j ≤ bs.length) (h : RunEndAt bs j) :
    j = bs.length ∨ ∃ b : UInt8, bs[j]? = some b ∧ isDigit b = false := by
  rcases h with hnone | ⟨b, hb, hrun⟩
  · left
    have hge := ge_of_getElem?_eq_none hnone
    have hj' : j ≤ bs.size := by simpa using hj
    show j = bs.size
    omega
  · exact Or.inr ⟨b, hb, isRunEnd_isDigit_false hrun⟩

/-- The bytes after an `int`: nothing, a fraction, an exponent, or both. -/
def TailShape (tail : Bytes) : Prop :=
  tail = ByteString.empty ∨
    (∃ fs : Bytes, Digits fs ∧ tail = 0x2E +: fs) ∨
    (∃ (fs es : Bytes), Digits fs ∧ ExpPart es ∧ tail = 0x2E +: (fs ++ es)) ∨
    (∃ es : Bytes, ExpPart es ∧ tail = es)

/-- The bytes at `[m, j)` after an `int` part. -/
def NumberTail (bs : Bytes) (m j : Nat) : Prop :=
  (bs.drop m).take (j - m) = ByteString.empty ∨
    (∃ fs : Bytes, Digits fs ∧ (bs.drop m).take (j - m) = 0x2E +: fs) ∨
    (∃ (fs es : Bytes), Digits fs ∧ ExpPart es ∧
      (bs.drop m).take (j - m) = 0x2E +: (fs ++ es)) ∨
    (∃ es : Bytes, ExpPart es ∧ (bs.drop m).take (j - m) = es)

theorem numberTail_of_tailShape {bs : Bytes} {m j : Nat} {tail : Bytes}
    (htake : (bs.drop m).take (j - m) = tail) (hshape : TailShape tail) :
    NumberTail bs m j := by
  rcases hshape with h0 | h1 | h2 | h3
  · rw [h0] at htake
    exact Or.inl htake
  · obtain ⟨fs, hfs, hteq⟩ := h1
    rw [hteq] at htake
    exact Or.inr (Or.inl ⟨fs, hfs, htake⟩)
  · obtain ⟨fs, es, hfs, hes, hteq⟩ := h2
    rw [hteq] at htake
    exact Or.inr (Or.inr (Or.inl ⟨fs, es, hfs, hes, htake⟩))
  · obtain ⟨es, hes, hteq⟩ := h3
    rw [hteq] at htake
    exact Or.inr (Or.inr (Or.inr ⟨es, hes, htake⟩))

theorem numberTail_stop {bs : Bytes} {m j : Nat} (hmj : m ≤ j) (hj : j ≤ bs.length)
    (htail : NumberTail bs m j) (hend : RunEndAt bs j) :
    m = bs.length ∨ ∃ b : UInt8, bs[m]? = some b ∧ isDigit b = false := by
  rcases htail with h0 | ⟨fs, hfs, h1⟩ | ⟨fs, es, hfs, hes, h2⟩ | ⟨es, hes, h3⟩
  · have hmj' : m = j := take_eq_empty_length hmj hj h0
    rw [hmj']
    exact stop_of_runEndAt hj hend
  · exact Or.inr ⟨0x2E, head_of_take_cons h1, isDigit_dot⟩
  · exact Or.inr ⟨0x2E, head_of_take_cons h2, isDigit_dot⟩
  · obtain ⟨e, sign, ds, he, hs, hd, rfl⟩ := expPart_shape hes
    exact Or.inr ⟨e, head_of_take_cons h3, by rcases he with rfl | rfl <;> decide⟩

/-! ### The exponent stage -/

theorem numberFinishExp_complete {bs : Bytes} {start m j : Nat} (hm : start < m)
    (hpre : RfcNumber0 ((bs.drop start).take (m - start)))
    (hmj : m ≤ j) (hj : j ≤ bs.length)
    (htail : ExpSuffix bs m j) (hend : RunEndAt bs j) :
    ∃ p : Parsed start, numberFinishExp bs start m hm = .done p ∧
      p.value = .number ((bs.drop start).take (j - start)) ∧ p.next = j := by
  unfold numberFinishExp
  cases he : bs[m]? with
  | none =>
      rcases htail with h0 | ⟨es, hes, h3⟩
      · have hmj' : m = j := take_eq_empty_length hmj hj h0
        subst m
        simp only [he]
        exact numberDone_complete hm hend
      · obtain ⟨e, sign, ds, he', hs, hd, rfl⟩ := expPart_shape hes
        have hhead := head_of_take_cons h3
        rw [he] at hhead
        exact absurd hhead (by simp)
  | some e =>
      rcases htail with h0 | ⟨es, hes, h3⟩
      · have hmj' : m = j := take_eq_empty_length hmj hj h0
        have hej : bs[j]? = some e := by rw [← hmj']; exact he
        have hrun : isRunEnd e = true := by
          rcases hend with hnone | ⟨c, hc, hr⟩
          · rw [hej] at hnone
            exact absurd hnone (by simp)
          · rw [hej] at hc
            have hce : e = c := Option.some.inj hc
            rw [← hce] at hr
            exact hr
        have hE : ¬ (e = 0x65 ∨ e = 0x45) := by
          intro h
          rcases h with rfl | rfl <;> exact absurd hrun (by decide)
        subst m
        simp only [he]
        rw [if_neg hE]
        exact numberDone_complete hm hend
      · obtain ⟨e', sign, ds, he', hs, hd, rfl⟩ := expPart_shape hes
        have hee : e = e' := by
          have hhead := head_of_take_cons h3
          rw [he] at hhead
          exact Option.some.inj hhead
        have hE : e = 0x65 ∨ e = 0x45 := by
          rw [hee]
          exact he'
        rw [← hee] at h3
        simp only [he]
        rw [if_pos hE]
        rcases hs with rfl | rfl | rfl
        · rw [ByteString.empty_append] at h3
          have hm1j : m + 1 ≤ j := by
            have hlen := congrArg ByteString.length h3
            have hmle : j - m ≤ (bs.drop m).length := by
              have hd := ByteString.length_drop bs m
              omega
            rw [ByteString.length_take, Nat.min_eq_left hmle, ByteString.length_cons] at hlen
            omega
          have htail1 : (bs.drop (m + 1)).take (j - (m + 1)) = ds := by
            have := tail_of_take_cons' (bs := bs) (i := m) (n := j - m) (by omega) he h3
            simpa [show j - m - 1 = j - (m + 1) by omega] using this
          rcases ByteString.eq_empty_or_cons ds with rfl | ⟨d0, ds', rfl⟩
          · cases hd
          · have hk : bs[m + 1]? = some d0 := head_of_take_cons htail1
            have hdig : isDigit d0 = true :=
              digits_getElem? hd 0 d0 (by rw [ByteString.length_cons]; omega)
                (by rw [ByteString.getElem?_cons_zero])
            have hsign : ¬ (bs[m + 1]? = some 0x2B ∨ bs[m + 1]? = some 0x2D) := by
              rw [hk]
              rintro (h | h)
              · exact isDigit_ne_plus hdig (Option.some.inj h)
              · exact isDigit_ne_minus hdig (Option.some.inj h)
            simp only [if_neg hsign]
            simp only [hk]
            simp only [if_pos hdig]
            have hdr := digitRunLen_eq_of_digits_stop (k := m + 1) (n := j)
              (ds := d0 +: ds') hm1j hj htail1 (digits_getElem? hd)
              (stop_of_runEndAt hj hend)
            have hidx : m + 1 + digitRunLen ((bs.drop (m + 1)).toList) = j := by
              rw [hdr]
              omega
            simp only [hidx]
            exact numberDone_complete (by omega) hend
        · rw [ByteString.cons_append, ByteString.empty_append] at h3
          have hm1j : m + 1 ≤ j := by
            have hlen := congrArg ByteString.length h3
            have hmle : j - m ≤ (bs.drop m).length := by
              have hd := ByteString.length_drop bs m
              omega
            rw [ByteString.length_take, Nat.min_eq_left hmle, ByteString.length_cons,
              ByteString.length_cons] at hlen
            omega
          have htail1 : (bs.drop (m + 1)).take (j - (m + 1)) = 0x2B +: ds := by
            have := tail_of_take_cons' (bs := bs) (i := m) (n := j - m) (by omega) he h3
            simpa [show j - m - 1 = j - (m + 1) by omega] using this
          have hk : bs[m + 1]? = some 0x2B := head_of_take_cons htail1
          have hm2j : (m + 1) + 1 ≤ j := by
            have hlen := congrArg ByteString.length htail1
            have hmle : j - (m + 1) ≤ (bs.drop (m + 1)).length := by
              have hd := ByteString.length_drop bs (m + 1)
              omega
            rw [ByteString.length_take, Nat.min_eq_left hmle, ByteString.length_cons] at hlen
            omega
          simp only [if_pos (Or.inl hk)]
          have htail2 : (bs.drop ((m + 1) + 1)).take (j - ((m + 1) + 1)) = ds := by
            have h1 : (bs.drop (m + 1)).take ((j - ((m + 1) + 1)) + 1) = 0x2B +: ds := by
              rw [show j - ((m + 1) + 1) + 1 = j - (m + 1) by omega]
              exact htail1
            exact tail_of_take_cons hk h1
          rcases ByteString.eq_empty_or_cons ds with rfl | ⟨d0, ds', rfl⟩
          · cases hd
          · have hk2 : bs[(m + 1) + 1]? = some d0 := head_of_take_cons htail2
            have hdig : isDigit d0 = true :=
              digits_getElem? hd 0 d0 (by rw [ByteString.length_cons]; omega)
                (by rw [ByteString.getElem?_cons_zero])
            simp only [hk2]
            simp only [if_pos hdig]
            have hdr := digitRunLen_eq_of_digits_stop (k := (m + 1) + 1) (n := j)
              (ds := d0 +: ds') hm2j hj htail2 (digits_getElem? hd)
              (stop_of_runEndAt hj hend)
            have hidx : (m + 1) + 1 + digitRunLen ((bs.drop ((m + 1) + 1)).toList) = j := by
              rw [hdr]
              omega
            simp only [hidx]
            exact numberDone_complete (by omega) hend
        · rw [ByteString.cons_append, ByteString.empty_append] at h3
          have hm1j : m + 1 ≤ j := by
            have hlen := congrArg ByteString.length h3
            have hmle : j - m ≤ (bs.drop m).length := by
              have hd := ByteString.length_drop bs m
              omega
            rw [ByteString.length_take, Nat.min_eq_left hmle, ByteString.length_cons,
              ByteString.length_cons] at hlen
            omega
          have htail1 : (bs.drop (m + 1)).take (j - (m + 1)) = 0x2D +: ds := by
            have := tail_of_take_cons' (bs := bs) (i := m) (n := j - m) (by omega) he h3
            simpa [show j - m - 1 = j - (m + 1) by omega] using this
          have hk : bs[m + 1]? = some 0x2D := head_of_take_cons htail1
          have hm2j : (m + 1) + 1 ≤ j := by
            have hlen := congrArg ByteString.length htail1
            have hmle : j - (m + 1) ≤ (bs.drop (m + 1)).length := by
              have hd := ByteString.length_drop bs (m + 1)
              omega
            rw [ByteString.length_take, Nat.min_eq_left hmle, ByteString.length_cons] at hlen
            omega
          simp only [if_pos (Or.inr hk)]
          have htail2 : (bs.drop ((m + 1) + 1)).take (j - ((m + 1) + 1)) = ds := by
            have h1 : (bs.drop (m + 1)).take ((j - ((m + 1) + 1)) + 1) = 0x2D +: ds := by
              rw [show j - ((m + 1) + 1) + 1 = j - (m + 1) by omega]
              exact htail1
            exact tail_of_take_cons hk h1
          rcases ByteString.eq_empty_or_cons ds with rfl | ⟨d0, ds', rfl⟩
          · cases hd
          · have hk2 : bs[(m + 1) + 1]? = some d0 := head_of_take_cons htail2
            have hdig : isDigit d0 = true :=
              digits_getElem? hd 0 d0 (by rw [ByteString.length_cons]; omega)
                (by rw [ByteString.getElem?_cons_zero])
            simp only [hk2]
            simp only [if_pos hdig]
            have hdr := digitRunLen_eq_of_digits_stop (k := (m + 1) + 1) (n := j)
              (ds := d0 +: ds') hm2j hj htail2 (digits_getElem? hd)
              (stop_of_runEndAt hj hend)
            have hidx : (m + 1) + 1 + digitRunLen ((bs.drop ((m + 1) + 1)).toList) = j := by
              rw [hdr]
              omega
            simp only [hidx]
            exact numberDone_complete (by omega) hend

/-! ### The fraction stage -/

theorem numberFinish_complete {bs : Bytes} {start m j : Nat} (hm : start < m)
    (hpre : IntSpan bs start m)
    (hmj : m ≤ j) (hj : j ≤ bs.length)
    (htail : NumberTail bs m j) (hend : RunEndAt bs j) :
    ∃ p : Parsed start, numberFinish bs start m hm = .done p ∧
      p.value = .number ((bs.drop start).take (j - start)) ∧ p.next = j := by
  unfold numberFinish
  cases hb : bs[m]? with
  | none =>
      have htail0 : ExpSuffix bs m j := by
        rcases htail with h0 | ⟨fs, hfs, h1⟩ | ⟨fs, es, hfs, hes, h2⟩ | ⟨es, hes, h3⟩
        · exact Or.inl h0
        · exfalso
          have hhead := head_of_take_cons h1
          rw [hb] at hhead
          exact absurd hhead (by simp)
        · exfalso
          have hhead := head_of_take_cons h2
          rw [hb] at hhead
          exact absurd hhead (by simp)
        · exfalso
          obtain ⟨e, sign, ds, he, hs, hd, rfl⟩ := expPart_shape hes
          have hhead := head_of_take_cons h3
          rw [hb] at hhead
          exact absurd hhead (by simp)
      simp only [hb]
      exact numberFinishExp_complete hm (intSpan_rfcNumber0 hpre) hmj hj htail0 hend
  | some b =>
      by_cases hdot : b = 0x2E
      · subst hdot
        rcases htail with h0 | ⟨fs, hfs, h1⟩ | ⟨fs, es, hfs, hes, h2⟩ | ⟨es, hes, h3⟩
        · exfalso
          have hmj' : m = j := take_eq_empty_length hmj hj h0
          rw [hmj'] at hb
          rcases hend with hnone | ⟨c, hc, hr⟩
          · rw [hb] at hnone
            exact absurd hnone (by simp)
          · rw [hb] at hc
            have hce : c = 0x2E := (Option.some.inj hc).symm
            rw [hce] at hr
            exact absurd hr (by decide)
        · have hm1j : m + 1 ≤ j := by
            have hlen := congrArg ByteString.length h1
            have hmle : j - m ≤ (bs.drop m).length := by
              have hd := ByteString.length_drop bs m
              omega
            rw [ByteString.length_take, Nat.min_eq_left hmle, ByteString.length_cons] at hlen
            omega
          have htail1 : (bs.drop (m + 1)).take (j - (m + 1)) = fs := by
            have := tail_of_take_cons' (bs := bs) (i := m) (n := j - m) (by omega) hb h1
            simpa [show j - m - 1 = j - (m + 1) by omega] using this
          simp only [hb]
          rcases ByteString.eq_empty_or_cons fs with rfl | ⟨d0, fs', rfl⟩
          · cases hfs
          · have hk : bs[m + 1]? = some d0 := head_of_take_cons htail1
            have hdig : isDigit d0 = true :=
              digits_getElem? hfs 0 d0 (by rw [ByteString.length_cons]; omega)
                (by rw [ByteString.getElem?_cons_zero])
            simp only [hk, if_pos hdig]
            have hdr := digitRunLen_eq_of_digits_stop (k := m + 1) (n := j)
              (ds := d0 +: fs') hm1j hj htail1 (digits_getElem? hfs)
              (stop_of_runEndAt hj hend)
            have hidx : m + 1 + digitRunLen ((bs.drop (m + 1)).toList) = j := by
              rw [hdr]
              omega
            simp only [hidx]
            have hspan : (bs.drop start).take (j - start) =
                (bs.drop start).take (m - start) ++ (0x2E +: (d0 +: fs')) := by
              rw [take_split bs hpre.1 hmj, h1]
            have hfrac : RfcNumber0 ((bs.drop start).take (j - start)) :=
              intSpan_frac_rfcNumber0 hpre hspan hfs
            exact numberFinishExp_complete (by omega) hfrac (Nat.le_refl j) hj
              (Or.inl (by rw [Nat.sub_self]; exact ByteString.take_zero (bs.drop j))) hend
        · have hm1j : m + 1 ≤ j := by
            have hlen := congrArg ByteString.length h2
            have hmle : j - m ≤ (bs.drop m).length := by
              have hd := ByteString.length_drop bs m
              omega
            rw [ByteString.length_take, Nat.min_eq_left hmle, ByteString.length_cons] at hlen
            have hfspos := digits_length_pos hfs
            omega
          have htail1 : (bs.drop (m + 1)).take (j - (m + 1)) = fs ++ es := by
            have := tail_of_take_cons' (bs := bs) (i := m) (n := j - m) (by omega) hb h2
            simpa [show j - m - 1 = j - (m + 1) by omega] using this
          rcases ByteString.eq_empty_or_cons fs with rfl | ⟨d0, fs', rfl⟩
          · cases hfs
          · have htail1' : (bs.drop (m + 1)).take (j - (m + 1)) = (d0 +: fs') ++ es := htail1
            have hnj : m + 1 + (d0 +: fs').length ≤ j := by
              have hlen := congrArg ByteString.length htail1'
              have hmle : j - (m + 1) ≤ (bs.drop (m + 1)).length := by
                have hdrop := ByteString.length_drop bs (m + 1)
                omega
              have hmin := Nat.min_eq_left hmle
              have htake_len : ((bs.drop (m + 1)).take (j - (m + 1))).length =
                  j - (m + 1) := by
                rw [ByteString.length_take, hmin]
              rw [htake_len, ByteString.length_append] at hlen
              omega
            obtain ⟨hfs_take, hes_take⟩ :=
              split_take_append (start := m + 1) (m := m + 1 + (d0 +: fs').length) (j := j)
                (x := d0 +: fs') (y := es) (by omega) hnj hj htail1'
                (by rw [ByteString.length_cons]; omega)
            obtain ⟨hint_take, -⟩ :=
              split_take_append (start := m) (m := m + 1 + (d0 +: fs').length) (j := j)
                (x := 0x2E +: (d0 +: fs')) (y := es) (by omega) hnj hj h2
                (by rw [ByteString.length_cons]; omega)
            simp only [hb]
            have hk : bs[m + 1]? = some d0 := head_of_take_cons hfs_take
            have hdig : isDigit d0 = true :=
              digits_getElem? hfs 0 d0 (by rw [ByteString.length_cons]; omega)
                (by rw [ByteString.getElem?_cons_zero])
            simp only [hk, if_pos hdig]
            obtain ⟨e, sign, ds, he, hsig, hd, hses⟩ := expPart_shape hes
            have hes_take' : (bs.drop (m + 1 + (d0 +: fs').length)).take
                (j - (m + 1 + (d0 +: fs').length)) = e +: (sign ++ ds) := by
              rw [← hses]
              exact hes_take
            have hnes : bs[m + 1 + (d0 +: fs').length]? = some e :=
              head_of_take_cons hes_take'
            have hedig : isDigit e = false := by
              rcases he with rfl | rfl <;> decide
            have hstop : m + 1 + (d0 +: fs').length = bs.length ∨
                ∃ b : UInt8, bs[m + 1 + (d0 +: fs').length]? = some b ∧
                  isDigit b = false :=
              Or.inr ⟨e, hnes, hedig⟩
            have hdr := digitRunLen_eq_of_digits_stop (k := m + 1)
              (n := m + 1 + (d0 +: fs').length)
              (ds := d0 +: fs') (by omega) (by omega) hfs_take (digits_getElem? hfs) hstop
            have hidx : m + 1 + digitRunLen ((bs.drop (m + 1)).toList) =
                m + 1 + (d0 +: fs').length := by
              rw [hdr]
              omega
            simp only [hidx]
            have hspan : (bs.drop start).take (m + 1 + (d0 +: fs').length - start) =
                (bs.drop start).take (m - start) ++ (0x2E +: (d0 +: fs')) := by
              rw [take_split bs hpre.1 (by omega), hint_take]
            have hfrac : RfcNumber0 ((bs.drop start).take
                (m + 1 + (d0 +: fs').length - start)) :=
              intSpan_frac_rfcNumber0 hpre hspan hfs
            exact numberFinishExp_complete (by omega) hfrac (by omega) hj
              (Or.inr ⟨es, hes, hes_take⟩) hend
        · exfalso
          obtain ⟨e, sign, ds, he, hsig, hd, rfl⟩ := expPart_shape hes
          have hhead := head_of_take_cons h3
          rw [hb] at hhead
          have hce : 0x2E = e := Option.some.inj hhead
          rcases he with he1 | he1
          · rw [he1] at hce
            exact absurd hce (by decide)
          · rw [he1] at hce
            exact absurd hce (by decide)
      · have htail0 : ExpSuffix bs m j := by
          rcases htail with h0 | ⟨fs, hfs, h1⟩ | ⟨fs, es, hfs, hes, h2⟩ | ⟨es, hes, h3⟩
          · exact Or.inl h0
          · exfalso
            have hhead := head_of_take_cons h1
            rw [hb] at hhead
            exact hdot (Option.some.inj hhead)
          · exfalso
            have hhead := head_of_take_cons h2
            rw [hb] at hhead
            exact hdot (Option.some.inj hhead)
          · exact Or.inr ⟨es, hes, h3⟩
        simp only [hb]
        split
        · rename_i heq
          exfalso
          exact hdot (Option.some.inj heq)
        · exact numberFinishExp_complete hm (intSpan_rfcNumber0 hpre) hmj hj htail0 hend

/-! ### The first-byte stage -/

theorem numberFirst_complete {bs : Bytes} {start j0 m j : Nat} {c0 : UInt8}
    (hsome : bs[j0]? = some c0) (hj0 : start ≤ j0)
    (hpre : (bs.drop start).take (j0 - start) = ByteString.empty ∨
            (bs.drop start).take (j0 - start) = ByteString.literal [0x2D])
    (hint : IntPart ((bs.drop j0).take (m - j0)))
    (hj0m : j0 < m) (hmj : m ≤ j)
    (htail : NumberTail bs m j) (hj : j ≤ bs.length) (hend : RunEndAt bs j) :
    ∃ p : Parsed start, numberFirst bs start j0 c0 hsome hj0 = .done p ∧
      p.value = .number ((bs.drop start).take (j - start)) ∧ p.next = j := by
  have hspan : (bs.drop start).take (m - start) =
      (bs.drop start).take (j0 - start) ++ (bs.drop j0).take (m - j0) :=
    take_split bs hj0 (by omega)
  have hispan : IntSpan bs start m :=
    ⟨by omega, (bs.drop start).take (j0 - start), (bs.drop j0).take (m - j0),
      hspan, hpre, hint⟩
  rcases intPart_shape hint with hzero | ⟨b, rest, hb1, hb2, hr, hrest⟩
  · have hm : m = j0 + 1 := by
      have hle : m - j0 ≤ (bs.drop j0).length := by
        have hdrop := ByteString.length_drop bs j0
        omega
      have hlen := congrArg ByteString.length hzero
      have hmin := Nat.min_eq_left hle
      rw [ByteString.length_take, hmin, ByteString.length_cons,
        ByteString.length_empty] at hlen
      omega
    have hc0 : c0 = 0x30 := by
      have hhead := head_of_take_cons hzero
      rw [hsome] at hhead
      exact Option.some.inj hhead
    subst c0
    subst m
    unfold numberFirst
    rw [if_pos rfl]
    exact numberFinish_complete (by omega) hispan hmj hj htail hend
  · have hc0 : c0 = b := by
      have hhead := head_of_take_cons hrest
      rw [hsome] at hhead
      exact Option.some.inj hhead
    subst c0
    have hdr : digitRunLen ((bs.drop j0).toList) = m - j0 := by
      apply digitRunLen_eq_of_digits_stop (k := j0) (n := m) (ds := b +: rest)
      · omega
      · omega
      · exact hrest
      · intro i b' hi hb'
        have hip' : IntPart (b +: rest) := by
          rw [hrest] at hint
          exact hint
        exact intPart_getElem? hip' i b' hi hb'
      · exact numberTail_stop hmj hj htail hend
    unfold numberFirst
    rw [if_neg (by intro h; rw [h] at hb1; exact absurd hb1 (by decide))]
    rw [dif_pos (show (0x31 : UInt8) ≤ b ∧ b ≤ 0x39 from ⟨hb1, hb2⟩)]
    have hidx : j0 + digitRunLen ((bs.drop j0).toList) = m := by
      omega
    simp only [hidx]
    exact numberFinish_complete (by omega) hispan hmj hj htail hend

theorem numberFirst_complete_of_split {bs : Bytes} {start j0 j m : Nat} {c0 : UInt8}
    {ip tail : Bytes}
    (hsome : bs[j0]? = some c0) (hj0 : start ≤ j0)
    (hpre : (bs.drop start).take (j0 - start) = ByteString.empty ∨
            (bs.drop start).take (j0 - start) = ByteString.literal [0x2D])
    (hint : IntPart ip) (hm : m = j0 + ip.length)
    (hbody : (bs.drop j0).take (j - j0) = ip ++ tail)
    (hshape : TailShape tail)
    (hj : j ≤ bs.length) (hend : RunEndAt bs j) :
    ∃ p : Parsed start, numberFirst bs start j0 c0 hsome hj0 = .done p ∧
      p.value = .number ((bs.drop start).take (j - start)) ∧ p.next = j := by
  have hipos : 0 < ip.length := number_intPart_length_pos hint
  have hj0m : j0 < m := by omega
  have hmj : m ≤ j := by
    have hlen := congrArg ByteString.length hbody
    have hmin : min (j - j0) ((bs.drop j0).length) = j - j0 := by
      apply Nat.min_eq_left
      have hdrop := ByteString.length_drop bs j0
      omega
    rw [ByteString.length_take, hmin, ByteString.length_append] at hlen
    omega
  have hxlen : ip.length = m - j0 := by omega
  obtain ⟨hxj, htail_take⟩ :=
    split_take_append (start := j0) (m := m) (j := j) (x := ip) (y := tail)
      (by omega) hmj hj hbody hxlen
  have htail : NumberTail bs m j := numberTail_of_tailShape htail_take hshape
  have hspan : (bs.drop start).take (m - start) =
      (bs.drop start).take (j0 - start) ++ (bs.drop j0).take (m - j0) :=
    take_split bs hj0 (by omega)
  have hispan : IntSpan bs start m :=
    ⟨by omega, (bs.drop start).take (j0 - start), ip, by rw [hspan, hxj], hpre, hint⟩
  exact numberFirst_complete hsome hj0 hpre (by rw [hxj]; exact hint) hj0m hmj
    htail hj hend

/-- The head byte of the body is a non-minus byte. -/
theorem intPart_body_head {bs : Bytes} {j0 j : Nat} {ip tail : Bytes}
    (hip : IntPart ip) (hbody : (bs.drop j0).take (j - j0) = ip ++ tail) :
    ∃ c : UInt8, bs[j0]? = some c ∧ c ≠ 0x2D := by
  rcases intPart_shape hip with hz | ⟨c, rest, hc1, hc2, hr, hrest⟩
  · have hcons : (bs.drop j0).take (j - j0) = 0x30 +: tail := by
      rw [hbody, hz, ByteString.cons_append, ByteString.empty_append]
    exact ⟨0x30, head_of_take_cons hcons, by decide⟩
  · have hcons : (bs.drop j0).take (j - j0) = c +: (rest ++ tail) := by
      rw [hbody, hrest, ByteString.cons_append]
    exact ⟨c, head_of_take_cons hcons, by
      intro h; rw [h] at hc1; exact absurd hc1 (by decide)⟩

/-- The no-minus dispatch of `numberAt`. -/
theorem numberAt_pos_time {bs : Bytes} {start j : Nat} {ip tail : Bytes}
    (hstj : start ≤ j) (hj : j ≤ bs.length) (hend : RunEndAt bs j)
    (hip : IntPart ip)
    (hbody : (bs.drop start).take (j - start) = ip ++ tail)
    (hshape : TailShape tail) :
    ∃ p : Parsed start, numberAt bs start = .done p ∧
      p.value = .number ((bs.drop start).take (j - start)) ∧ p.next = j := by
  obtain ⟨c, hhead, hc⟩ := intPart_body_head hip hbody
  have hpre : (bs.drop start).take (start - start) = ByteString.empty ∨
      (bs.drop start).take (start - start) = ByteString.literal [0x2D] :=
    Or.inl (by rw [Nat.sub_self]; exact ByteString.take_zero (bs.drop start))
  unfold numberAt
  split
  · rename_i hneg
    exfalso
    rw [hhead] at hneg
    exact hc (Option.some.inj hneg)
  · split
    · rename_i hnone
      exfalso
      rw [hhead] at hnone
      exact absurd hnone (by simp)
    · rename_i c0 hsome
      have hc0 : c0 = c := by
        rw [hhead] at hsome
        exact (Option.some.inj hsome).symm
      subst c0
      exact numberFirst_complete_of_split hsome (Nat.le_refl start) hpre hip rfl hbody hshape hj hend

/-- The minus dispatch of `numberAt`. -/
theorem numberAt_neg_time {bs : Bytes} {start j : Nat} {ip tail : Bytes}
    (h0 : bs[start]? = some 0x2D) (hj : j ≤ bs.length) (hend : RunEndAt bs j)
    (hip : IntPart ip)
    (hbody : (bs.drop (start + 1)).take (j - (start + 1)) = ip ++ tail)
    (hshape : TailShape tail) :
    ∃ p : Parsed start, numberAt bs start = .done p ∧
      p.value = .number ((bs.drop start).take (j - start)) ∧ p.next = j := by
  obtain ⟨c, hhead, hc⟩ := intPart_body_head hip hbody
  have hpre : (bs.drop start).take ((start + 1) - start) = ByteString.empty ∨
      (bs.drop start).take ((start + 1) - start) = ByteString.literal [0x2D] := by
    right
    have := take_drop_succ bs h0 (n := 0)
    rw [show start + 1 - start = 0 + 1 by omega]
    simpa [ByteString.take_zero, ByteString.literal_cons, ByteString.empty] using this
  unfold numberAt
  split
  · split
    · rename_i hnone
      exfalso
      rw [hhead] at hnone
      exact absurd hnone (by simp)
    · rename_i c0 hsome
      have hc0 : c0 = c := by
        rw [hhead] at hsome
        exact (Option.some.inj hsome).symm
      subst c0
      exact numberFirst_complete_of_split hsome (by omega) hpre hip rfl hbody hshape hj hend
  · rename_i hnot
    exact absurd h0 hnot

theorem numberAt_complete {bs : Bytes} {start : Nat} {lex : Bytes} {j : Nat}
    (hlex : RfcNumber lex) (hnat : NumberAt bs start j)
    (heq : lex = (bs.drop start).take (j - start))
    (hj : j ≤ bs.length) (hend : RunEndAt bs j) :
    ∃ p : Parsed start, numberAt bs start = .done p ∧
      p.value = .number lex ∧ p.next = j := by
  obtain ⟨hstj, -⟩ := hnat
  rw [heq] at hlex ⊢
  rcases rfcNumber_shape hlex with ⟨body, hb, hbody_eq⟩ | ⟨body, hb, hbody_eq⟩
  · have htake : (bs.drop start).take (j - start) = body := hbody_eq
    rcases numBody_shape hb with ⟨ip, hip, hbeq⟩ | ⟨ip, fs, hip, hfs, hbeq⟩ |
      ⟨ip, es, hip, hes, hbeq⟩ | ⟨ip, fs, es, hip, hfs, hes, hbeq⟩
    · rw [hbeq] at htake
      have htake' : (bs.drop start).take (j - start) = ip ++ ByteString.empty := by
        rw [ByteString.append_empty]
        exact htake
      exact numberAt_pos_time hstj hj hend hip htake' (Or.inl rfl)
    · rw [hbeq] at htake
      exact numberAt_pos_time hstj hj hend hip htake
        (Or.inr (Or.inl ⟨fs, hfs, rfl⟩))
    · rw [hbeq] at htake
      exact numberAt_pos_time hstj hj hend hip htake
        (Or.inr (Or.inr (Or.inr ⟨es, hes, rfl⟩)))
    · rw [hbeq] at htake
      have htake' : (bs.drop start).take (j - start) = ip ++ (0x2E +: (fs ++ es)) := by
        rw [htake, ByteString.append_assoc, ByteString.cons_append]
      exact numberAt_pos_time hstj hj hend hip htake'
        (Or.inr (Or.inr (Or.inl ⟨fs, es, hfs, hes, rfl⟩)))
  · have htake : (bs.drop start).take (j - start) = 0x2D +: body := hbody_eq
    have h0 : bs[start]? = some 0x2D := head_of_take_cons htake
    have hstartj : start < j := by
      have hlen := congrArg ByteString.length htake
      have hmle : j - start ≤ (bs.drop start).length := by
        have hdrop := ByteString.length_drop bs start
        omega
      have hmin := Nat.min_eq_left hmle
      rw [ByteString.length_take, hmin, ByteString.length_cons] at hlen
      omega
    have hbody0 : (bs.drop (start + 1)).take (j - (start + 1)) = body := by
      have := tail_of_take_cons' (bs := bs) (i := start) (n := j - start) (by omega) h0 htake
      simpa [show j - start - 1 = j - (start + 1) by omega] using this
    rcases numBody_shape hb with ⟨ip, hip, hbeq⟩ | ⟨ip, fs, hip, hfs, hbeq⟩ |
      ⟨ip, es, hip, hes, hbeq⟩ | ⟨ip, fs, es, hip, hfs, hes, hbeq⟩
    · rw [hbeq] at hbody0
      have hbody0' : (bs.drop (start + 1)).take (j - (start + 1)) = ip ++ ByteString.empty := by
        rw [ByteString.append_empty]
        exact hbody0
      exact numberAt_neg_time h0 hj hend hip hbody0' (Or.inl rfl)
    · rw [hbeq] at hbody0
      exact numberAt_neg_time h0 hj hend hip hbody0
        (Or.inr (Or.inl ⟨fs, hfs, rfl⟩))
    · rw [hbeq] at hbody0
      exact numberAt_neg_time h0 hj hend hip hbody0
        (Or.inr (Or.inr (Or.inr ⟨es, hes, rfl⟩)))
    · rw [hbeq] at hbody0
      have hbody0' : (bs.drop (start + 1)).take (j - (start + 1)) =
          ip ++ (0x2E +: (fs ++ es)) := by
        rw [hbody0, ByteString.append_assoc, ByteString.cons_append]
      exact numberAt_neg_time h0 hj hend hip hbody0'
        (Or.inr (Or.inr (Or.inl ⟨fs, es, hfs, hes, rfl⟩)))

/-! ## Number completeness realizers -/

theorem numberComplete_holds (bs : Bytes) : NumberComplete bs := by
  intro start lex j hrn hnat heq hj hend
  exact numberAt_complete hrn hnat heq hj hend

/-! ## The contract realizers -/

theorem literalSound_holds (bs : Bytes) : LiteralSound bs := by
  intro start p hd
  obtain ⟨hva, hstop, hv⟩ := literalAt_done hd
  exact ⟨hva, hv, hstop⟩

theorem numberSound_holds (bs : Bytes) : NumberSound bs := by
  intro start p hd
  obtain ⟨hva, hval, hstop⟩ := numberAt_done hd
  exact ⟨hva, ⟨_, hval⟩, hstop⟩

theorem literalComplete_holds (bs : Bytes) : LiteralComplete bs := by
  intro start v j h hshape hend
  exact literalAt_complete h hshape hend

/-! ## Concrete witnesses -/

/-- `true` scans to the literal value. -/
theorem number_witness_true :
    ∃ p : Parsed 0, literalAt (ByteString.literal [0x74, 0x72, 0x75, 0x65]) 0 = .done p := by
  have hpre : HasPrefix (ByteString.literal [0x74, 0x72, 0x75, 0x65]) 0
      (ByteString.literal [0x74, 0x72, 0x75, 0x65]) := rfl
  obtain ⟨p, hp, -, -⟩ :=
    literalAt_complete (ValueAt.true hpre) (Or.inl rfl) (Or.inl (by decide))
  exact ⟨p, hp⟩

/-- `null` scans to the null value. -/
theorem number_witness_null :
    ∃ p : Parsed 0, literalAt (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) 0 = .done p := by
  have hpre : HasPrefix (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) 0
      (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]) := rfl
  obtain ⟨p, hp, -, -⟩ :=
    literalAt_complete (ValueAt.null hpre) (Or.inr (Or.inr rfl)) (Or.inl (by decide))
  exact ⟨p, hp⟩

/-- The leading zero (`01`) is refused as a number. -/
theorem witness_leading_zero :
    numberAt (ByteString.literal [0x30, 0x31]) 0 = .bad ⟨.badNumber, 1⟩ := by
  decide

/-- `1e2` scans to the number. -/
theorem witness_exp :
    ∃ p : Parsed 0,
      numberAt (ByteString.literal [0x31, 0x65, 0x32]) 0 = .done p := by
  have hlit : ByteString.literal [0x31, 0x65, 0x32] =
      0x31 +: (0x65 +: (0x32 +: ByteString.empty)) := by
    apply ByteString.eq_of_toList_eq
    simp only [ByteString.toList_literal, ByteString.toList_cons, ByteString.toList_empty]
  have hip : IntPart (0x31 +: ByteString.empty) :=
    IntPart.lead (by decide) (by decide) Digits0.nil
  have hds : Digits (0x32 +: ByteString.empty) := Digits.one (by decide)
  have hexp : ExpPart (0x65 +: (ByteString.empty ++ (0x32 +: ByteString.empty))) :=
    ExpPart.mk (e := 0x65) (sign := ByteString.empty) (ds := 0x32 +: ByteString.empty)
      (Or.inl rfl) (Or.inl rfl) hds
  have hrn : RfcNumber (ByteString.literal [0x31, 0x65, 0x32]) := by
    rw [hlit]
    simpa [ByteString.cons_append, ByteString.empty_append] using
      (RfcNumber.pos (NumBody.exp hip hexp))
  have htake : (ByteString.literal [0x31, 0x65, 0x32]).take 3 =
      ByteString.literal [0x31, 0x65, 0x32] := by
    apply ByteString.eq_of_toList_eq
    simp [ByteString.toList_take, ByteString.toList_literal]
  have hnat : NumberAt (ByteString.literal [0x31, 0x65, 0x32]) 0 3 := by
    refine ⟨by omega, ?_⟩
    rw [ByteString.drop_zero, show 3 - 0 = 3 by omega, htake]
    exact hrn
  have hend : RunEndAt (ByteString.literal [0x31, 0x65, 0x32]) 3 := by
    left
    rw [ByteString.getElem?_literal]
    rfl
  have hj : 3 ≤ (ByteString.literal [0x31, 0x65, 0x32]).length := by
    simp [ByteString.length_eq_size]
  obtain ⟨p, hp, -, -⟩ := numberAt_complete hrn hnat
    (by simpa [ByteString.drop_zero] using htake.symm) hj hend
  exact ⟨p, hp⟩

/-- `-0.5` scans to the number. -/
theorem witness_neg_frac :
    ∃ p : Parsed 0,
      numberAt (ByteString.literal [0x2D, 0x30, 0x2E, 0x35]) 0 = .done p := by
  have hlit : ByteString.literal [0x2D, 0x30, 0x2E, 0x35] =
      0x2D +: (0x30 +: (0x2E +: (0x35 +: ByteString.empty))) := by
    apply ByteString.eq_of_toList_eq
    simp only [ByteString.toList_literal, ByteString.toList_cons, ByteString.toList_empty]
  have hfs : Digits (0x35 +: ByteString.empty) := Digits.one (by decide)
  have hrn : RfcNumber (ByteString.literal [0x2D, 0x30, 0x2E, 0x35]) := by
    rw [hlit]
    simpa [ByteString.cons_append, ByteString.empty_append] using
      (RfcNumber.neg (NumBody.frac IntPart.zero hfs))
  have htake : (ByteString.literal [0x2D, 0x30, 0x2E, 0x35]).take 4 =
      ByteString.literal [0x2D, 0x30, 0x2E, 0x35] := by
    apply ByteString.eq_of_toList_eq
    simp [ByteString.toList_take, ByteString.toList_literal]
  have hnat : NumberAt (ByteString.literal [0x2D, 0x30, 0x2E, 0x35]) 0 4 := by
    refine ⟨by omega, ?_⟩
    rw [ByteString.drop_zero, show 4 - 0 = 4 by omega, htake]
    exact hrn
  have hend : RunEndAt (ByteString.literal [0x2D, 0x30, 0x2E, 0x35]) 4 := by
    left
    rw [ByteString.getElem?_literal]
    rfl
  have hj : 4 ≤ (ByteString.literal [0x2D, 0x30, 0x2E, 0x35]).length := by
    simp [ByteString.length_eq_size]
  obtain ⟨p, hp, -, -⟩ := numberAt_complete hrn hnat
    (by simpa [ByteString.drop_zero] using htake.symm) hj hend
  exact ⟨p, hp⟩

/-- A trailing dot (`1.`) is refused as a number. -/
theorem witness_trailing_dot :
    numberAt (ByteString.literal [0x31, 0x2E]) 0 = .bad ⟨.badNumber, 2⟩ := by
  have h0 : (ByteString.literal [0x31, 0x2E])[0]? = some 0x31 := by
    rw [ByteString.getElem?_literal]; rfl
  have h1 : (ByteString.literal [0x31, 0x2E])[1]? = some 0x2E := by
    rw [ByteString.getElem?_literal]; rfl
  have h2 : (ByteString.literal [0x31, 0x2E])[2]? = none := by
    rw [ByteString.getElem?_literal]; rfl
  unfold numberAt
  split
  · rename_i hneg
    rw [h0] at hneg
    exact absurd hneg (by decide)
  · split
    · rename_i hnone
      rw [h0] at hnone
      exact absurd hnone (by decide)
    · rename_i c0 hsome
      have hc : c0 = 0x31 := by
        rw [h0] at hsome
        exact (Option.some.inj hsome).symm
      subst c0
      unfold numberFirst
      split
      · rename_i h30
        exact absurd h30 (by decide)
      · split
        · have hdr : ((ByteString.literal [0x31, 0x2E]).drop 0).toList = [0x31, 0x2E] := by
            rw [ByteString.drop_zero, ByteString.toList_literal]
          have hdrl : digitRunLen ((ByteString.literal [0x31, 0x2E]).drop 0).toList = 1 := by
            rw [hdr]
            decide
          simp only [hdrl]
          unfold numberFinish
          simp only [h1, h2]
        · rename_i hnle
          exact absurd (by decide : (0x31 : UInt8) ≤ 0x31 ∧ 0x31 ≤ 0x39) hnle

#print axioms literalAt_done
#print axioms literalAt_complete
#print axioms numberDone_sound
#print axioms numberFinishExp_sound
#print axioms numberFinish_sound
#print axioms numberFirst_sound
#print axioms numberAt_done
#print axioms numberAt_done_le
#print axioms literalSound_holds
#print axioms numberSound_holds
#print axioms literalComplete_holds
#print axioms numberFinishExp_complete
#print axioms numberFinish_complete
#print axioms numberFirst_complete
#print axioms numberAt_complete
#print axioms numberComplete_holds

#print axioms number_witness_true
#print axioms number_witness_null
#print axioms witness_leading_zero
#print axioms witness_trailing_dot
#print axioms witness_exp
#print axioms witness_neg_frac

end Zjson.ParserProof.ModelFused
