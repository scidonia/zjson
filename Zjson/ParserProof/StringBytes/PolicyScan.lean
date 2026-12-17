/-
# `tw_body_scan` policy model

The pinned `llzig_body_scan` body (`kernel/json/tape_bodyscan.h`): a byte-wise
scan for the first noncharacter and the first surrogate, advancing by the lead
byte's length, with no UTF-8 validation. The output is `TwScan`: the noncharacter
and surrogate flags, the noncharacter's index (meaningful when found), and the
surrogate's index with the `size_t` sentinel `2^64 - 1` when not found.

The scan is not a UTF-8 validator. `ED A0 80` is a surrogate to this scan while
the reference calls it `badUTF8`; the divergence witnesses at the end of the
module record that classification.
-/
import Zjson.ParserProof.StringBytes.RawVerdict
import LeanLLVM.JSON.Bytes

namespace Zjson.ParserProof.StringBytes

open LeanLLVM.JSON

set_option maxRecDepth 10000


/-- The policy scan's result: the two flags and the two first indices. -/
structure TwScan where
  nonchar : Bool
  surrogate : Bool
  nc : Nat
  sur : Nat
deriving DecidableEq, Repr

/-- The public flag word: bit 0 noncharacter, bit 1 surrogate. -/
def TwScan.flags (t : TwScan) : Nat :=
  (if t.nonchar then 1 else 0) + (if t.surrogate then 2 else 0)

/-- The three-byte branch's code point, in place-value form. On the branch's
lead range (`EE`/`EF`) this is the kernel's masked-shift value. -/
def cp3 (b0 b1 b2 : Nat) : Nat :=
  (b0 - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80)

/-- The four-byte branch's code point, in place-value form. On the branch's
lead range (`F0..F4`) this is the kernel's masked-shift value. -/
def cp4 (b0 b1 b2 b3 : Nat) : Nat :=
  (b0 - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 +
    (b2 - 0x80) * 0x40 + (b3 - 0x80)

/-- A code point in the surrogate range. -/
def IsSurrogateCp (cp : Nat) : Prop := 0xD800 ≤ cp ∧ cp ≤ 0xDFFF

instance (cp : Nat) : Decidable (IsSurrogateCp cp) := by
  unfold IsSurrogateCp
  infer_instance

/-- `tw_body_scan`'s loop over the body's bytes, with body-relative indices.
`sur` starts at the `size_t` sentinel `2^64 - 1`, `nc` at `0`. -/
def twScanFrom : List Nat → Nat → Bool → Nat → TwScan
  | [], _, found, nc => ⟨found, false, nc, 18446744073709551615⟩
  | b :: t, base, found, nc =>
      if b < 0xED then twScanFrom t (base + 1) found nc
      else if b = 0xED then
        match ht : t with
        | b1 :: _ =>
            if 0xA0 ≤ b1 ∧ b1 ≤ 0xBF then ⟨found, true, nc, base⟩
            else twScanFrom (t.drop 2) (base + 3) found nc
        | [] => twScanFrom (t.drop 2) (base + 3) found nc
      else if b < 0xF0 then
        match ht : t with
        | b1 :: b2 :: _ =>
            let cp := cp3 b b1 b2
            if IsNoncharacter cp then
              (if found then twScanFrom (t.drop 2) (base + 3) found nc
               else twScanFrom (t.drop 2) (base + 3) true base)
            else twScanFrom (t.drop 2) (base + 3) found nc
        | _ => twScanFrom (t.drop 2) (base + 3) found nc
      else if b < 0xF5 then
        match ht : t with
        | b1 :: b2 :: b3 :: _ =>
            let cp := cp4 b b1 b2 b3
            if IsSurrogateCp cp then ⟨found, true, nc, base⟩
            else if IsNoncharacter cp then
              (if found then twScanFrom (t.drop 3) (base + 4) found nc
               else twScanFrom (t.drop 3) (base + 4) true base)
            else twScanFrom (t.drop 3) (base + 4) found nc
        | _ => twScanFrom (t.drop 3) (base + 4) found nc
      else twScanFrom t (base + 1) found nc
termination_by body => body.length
decreasing_by
  all_goals
    try rw [ht] at *
    simp only [List.length_cons, List.length_drop] at *
    omega

/-- `tw_body_scan` at the body's first byte. -/
def twBodyScan (bs : List Nat) : TwScan := twScanFrom bs 0 false 0

@[simp] theorem twScanFrom_nil (base : Nat) (found : Bool) (nc : Nat) :
    twScanFrom [] base found nc = ⟨found, false, nc, 18446744073709551615⟩ := by
  unfold twScanFrom
  rfl

/-! ## Unfolding equations -/

theorem twScanFrom_skip {b : Nat} {t : List Nat} {base : Nat} {found : Bool}
    {nc : Nat} (hb : b < 0xED) :
    twScanFrom (b :: t) base found nc = twScanFrom t (base + 1) found nc := by
  conv => lhs; rw [twScanFrom.eq_def]
  simp [hb]

theorem twScanFrom_ed_sur {b1 : Nat} {t : List Nat} {base : Nat} {found : Bool}
    {nc : Nat} (h1 : 0xA0 ≤ b1) (h2 : b1 ≤ 0xBF) :
    twScanFrom (0xED :: b1 :: t) base found nc = ⟨found, true, nc, base⟩ := by
  conv => lhs; rw [twScanFrom.eq_def]
  simp [h1, h2]

theorem twScanFrom_ed_nosur {b1 : Nat} {t : List Nat} {base : Nat} {found : Bool}
    {nc : Nat} (h1 : ¬ (0xA0 ≤ b1 ∧ b1 ≤ 0xBF)) :
    twScanFrom (0xED :: b1 :: t) base found nc =
      twScanFrom (t.drop 1) (base + 3) found nc := by
  conv => lhs; rw [twScanFrom.eq_def]
  simp [h1]

theorem twScanFrom_three {b0 b1 b2 : Nat} {t : List Nat} {base : Nat}
    {found : Bool} {nc : Nat}
    (hge : 0xED ≤ b0) (hne : b0 ≠ 0xED) (hlt : b0 < 0xF0) :
    twScanFrom (b0 :: b1 :: b2 :: t) base found nc =
      (if IsNoncharacter (cp3 b0 b1 b2) then
        (if found then twScanFrom t (base + 3) found nc
         else twScanFrom t (base + 3) true base)
      else twScanFrom t (base + 3) found nc) := by
  have h1 : ¬ b0 < 0xED := by omega
  conv => lhs; rw [twScanFrom.eq_def]
  simp [h1, hne, hlt]

theorem twScanFrom_four {b0 b1 b2 b3 : Nat} {t : List Nat} {base : Nat}
    {found : Bool} {nc : Nat}
    (hge : 0xED ≤ b0) (hne : b0 ≠ 0xED) (hge3 : ¬ b0 < 0xF0) (hlt : b0 < 0xF5) :
    twScanFrom (b0 :: b1 :: b2 :: b3 :: t) base found nc =
      (if IsSurrogateCp (cp4 b0 b1 b2 b3) then ⟨found, true, nc, base⟩
       else if IsNoncharacter (cp4 b0 b1 b2 b3) then
        (if found then twScanFrom t (base + 4) found nc
         else twScanFrom t (base + 4) true base)
       else twScanFrom t (base + 4) found nc) := by
  have h1 : ¬ b0 < 0xED := by omega
  have h2 : ¬ b0 < 0xF0 := hge3
  conv => lhs; rw [twScanFrom.eq_def]
  simp [h1, hne, h2, hlt]

theorem twScanFrom_five {b0 : Nat} {t : List Nat} {base : Nat} {found : Bool}
    {nc : Nat} (hge : 0xF5 ≤ b0) :
    twScanFrom (b0 :: t) base found nc = twScanFrom t (base + 1) found nc := by
  have h1 : ¬ b0 < 0xED := by omega
  have h2 : b0 ≠ 0xED := by omega
  have h3 : ¬ b0 < 0xF0 := by omega
  have h4 : ¬ b0 < 0xF5 := by omega
  conv => lhs; rw [twScanFrom.eq_def]
  simp [h1, h2, h3, h4]

/-! ## A run of ASCII bytes -/

/-- A run of bytes below `0xED` advances one byte at a time, preserving the
flags and the recorded noncharacter index; it is appended to `rest`. -/
theorem twScanFrom_ascii_run : ∀ (bs : List Nat) (base : Nat) (found : Bool)
    (nc : Nat) (rest : List Nat),
    (∀ j, j < bs.length → bs.getD j 0 < 0xED) →
    twScanFrom (bs ++ rest) base found nc =
      twScanFrom rest (base + bs.length) found nc := by
  intro bs
  induction bs with
  | nil =>
      intro base found nc rest _
      simp
  | cons b t ih =>
      intro base found nc rest h
      simp only [List.cons_append, List.length_cons]
      rw [twScanFrom_skip (b := b) (t := t ++ rest)
        (by simpa using h 0 (by simp))]
      rw [ih (base + 1) found nc rest (by
        intro j hj
        have := h (j + 1) (by simp only [List.length_cons]; omega)
        simpa using this)]
      rw [show base + 1 + t.length = base + (t.length + 1) by omega]

/-- Two ASCII bytes advance the scan by two. -/
theorem twScanFrom_esc2 {e : Nat} {rest : List Nat} {base : Nat} {found : Bool}
    {nc : Nat} (he : e < 0xED) :
    twScanFrom (0x5C :: e :: rest) base found nc = twScanFrom rest (base + 2) found nc := by
  rw [twScanFrom_skip (b := 0x5C) (t := e :: rest) (by omega),
    twScanFrom_skip (b := e) (t := rest) he]
/-- Six ASCII bytes advance the scan by six. -/
theorem twScanFrom_esc6 {h0 h1 h2 h3 : Nat} {rest : List Nat} {base : Nat}
    {found : Bool} {nc : Nat}
    (h0' : h0 < 0xED) (h1' : h1 < 0xED) (h2' : h2 < 0xED) (h3' : h3 < 0xED) :
    twScanFrom (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 :: rest) base found nc =
      twScanFrom rest (base + 6) found nc := by
  rw [twScanFrom_skip (b := 0x5C) (t := 0x75 :: h0 :: h1 :: h2 :: h3 :: rest) (by omega),
    twScanFrom_skip (b := 0x75) (t := h0 :: h1 :: h2 :: h3 :: rest) (by omega),
    twScanFrom_skip (b := h0) (t := h1 :: h2 :: h3 :: rest) h0',
    twScanFrom_skip (b := h1) (t := h2 :: h3 :: rest) h1',
    twScanFrom_skip (b := h2) (t := h3 :: rest) h2',
    twScanFrom_skip (b := h3) (t := rest) h3']
/-- Twelve ASCII bytes advance the scan by twelve. -/
theorem twScanFrom_esc12 {h0 h1 h2 h3 l0 l1 l2 l3 : Nat} {rest : List Nat}
    {base : Nat} {found : Bool} {nc : Nat}
    (h0' : h0 < 0xED) (h1' : h1 < 0xED) (h2' : h2 < 0xED) (h3' : h3 < 0xED)
    (l0' : l0 < 0xED) (l1' : l1 < 0xED) (l2' : l2 < 0xED) (l3' : l3 < 0xED) :
    twScanFrom
        (0x5C :: 0x75 :: h0 :: h1 :: h2 :: h3 ::
          0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest) base found nc =
      twScanFrom rest (base + 12) found nc := by
  rw [twScanFrom_esc6 (h0 := h0) (h1 := h1) (h2 := h2) (h3 := h3)
      (rest := 0x5C :: 0x75 :: l0 :: l1 :: l2 :: l3 :: rest)
      h0' h1' h2' h3',
    twScanFrom_esc6 (h0 := l0) (h1 := l1) (h2 := l2) (h3 := l3)
      (rest := rest) l0' l1' l2' l3']
/-! ## Scan-state invariants -/

/-- Once a noncharacter is recorded the flag stays set and the index stays put;
without a noncharacter the index is unchanged; without a surrogate the sentinel
is kept. -/
theorem twScanFrom_state : ∀ (bs : List Nat) (base : Nat) (found : Bool) (nc : Nat),
    (found = true → (twScanFrom bs base found nc).nonchar = true ∧
       (twScanFrom bs base found nc).nc = nc) ∧
    ((twScanFrom bs base found nc).nonchar = false →
       (twScanFrom bs base found nc).nc = nc) ∧
    ((twScanFrom bs base found nc).surrogate = false →
       (twScanFrom bs base found nc).sur = 18446744073709551615) := by
  have key : ∀ n, ∀ bs : List Nat, bs.length = n →
      ∀ base found nc,
      (found = true → (twScanFrom bs base found nc).nonchar = true ∧
         (twScanFrom bs base found nc).nc = nc) ∧
      ((twScanFrom bs base found nc).nonchar = false →
         (twScanFrom bs base found nc).nc = nc) ∧
      ((twScanFrom bs base found nc).surrogate = false →
         (twScanFrom bs base found nc).sur = 18446744073709551615) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro bs hlen base found nc
      cases bs with
      | nil =>
          refine ⟨?_, ?_, ?_⟩ <;> simp [twScanFrom_nil]
      | cons b t =>
        by_cases h1 : b < 0xED
        · rw [twScanFrom_skip (b := b) (t := t) h1]
          have hlt : t.length < n := by simp only [List.length_cons] at hlen ⊢; omega
          exact ih t.length hlt t rfl (base + 1) found nc
        · by_cases h2 : b = 0xED
          · subst h2
            cases t with
            | nil =>
                have hval : twScanFrom (0xED :: []) base found nc =
                    ⟨found, false, nc, 18446744073709551615⟩ := by
                  conv => lhs; rw [twScanFrom.eq_def]
                  simp [twScanFrom_nil]
                rw [hval]
                refine ⟨?_, ?_, ?_⟩ <;> simp
            | cons b1 t1 =>
                by_cases hs : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF
                · rw [twScanFrom_ed_sur (b1 := b1) (t := t1) hs.1 hs.2]
                  refine ⟨?_, ?_, ?_⟩ <;> simp
                · rw [twScanFrom_ed_nosur (b1 := b1) (t := t1) hs]
                  cases t1 with
                  | nil => simp [twScanFrom_nil]
                  | cons a t1' =>
                      have hlt : t1'.length < n := by
                        simp only [List.length_cons] at hlen ⊢; omega
                      simpa using ih t1'.length hlt t1' rfl (base + 3) found nc
          · by_cases h3 : b < 0xF0
            · cases t with
              | nil =>
                  have hval : twScanFrom (b :: []) base found nc =
                      ⟨found, false, nc, 18446744073709551615⟩ := by
                    conv => lhs; rw [twScanFrom.eq_def]
                    simp [twScanFrom_nil, h1, h2, h3]
                  rw [hval]
                  refine ⟨?_, ?_, ?_⟩ <;> simp
              | cons b1 t1 =>
                  cases t1 with
                  | nil =>
                      have hval : twScanFrom (b :: b1 :: []) base found nc =
                          ⟨found, false, nc, 18446744073709551615⟩ := by
                        conv => lhs; rw [twScanFrom.eq_def]
                        simp [twScanFrom_nil, h1, h2, h3]
                      rw [hval]
                      refine ⟨?_, ?_, ?_⟩ <;> simp
                  | cons b2 t2 =>
                      rw [twScanFrom_three (b0 := b) (b1 := b1) (b2 := b2) (t := t2)
                        (by omega) h2 h3]
                      by_cases hnc : IsNoncharacter (cp3 b b1 b2) = true
                      · rw [if_pos hnc]
                        by_cases hfnd : found = true
                        · rw [if_pos hfnd]
                          have hlt : t2.length < n := by
                            simp only [List.length_cons] at hlen ⊢; omega
                          exact ih t2.length hlt t2 rfl (base + 3) found nc
                        · rw [if_neg hfnd]
                          have hlt : t2.length < n := by
                            simp only [List.length_cons] at hlen ⊢; omega
                          have hi := ih t2.length hlt t2 rfl (base + 3) true base
                          refine ⟨?_, ?_, ?_⟩
                          · intro h; exact absurd h hfnd
                          · intro hb
                            have hn : (twScanFrom t2 (base + 3) true base).nonchar = true :=
                              (hi.1 rfl).1
                            rw [hn] at hb
                            exact absurd hb (by simp)
                          · exact hi.2.2
                      · rw [if_neg hnc]
                        have hlt : t2.length < n := by
                          simp only [List.length_cons] at hlen ⊢; omega
                        exact ih t2.length hlt t2 rfl (base + 3) found nc
            · by_cases h4 : b < 0xF5
              · cases t with
                | nil =>
                    have hval : twScanFrom (b :: []) base found nc =
                        ⟨found, false, nc, 18446744073709551615⟩ := by
                      conv => lhs; rw [twScanFrom.eq_def]
                      simp [twScanFrom_nil, h1, h2, h3, h4]
                    rw [hval]
                    refine ⟨?_, ?_, ?_⟩ <;> simp
                | cons b1 t1 =>
                    cases t1 with
                    | nil =>
                        have hval : twScanFrom (b :: b1 :: []) base found nc =
                            ⟨found, false, nc, 18446744073709551615⟩ := by
                          conv => lhs; rw [twScanFrom.eq_def]
                          simp [twScanFrom_nil, h1, h2, h3, h4]
                        rw [hval]
                        refine ⟨?_, ?_, ?_⟩ <;> simp
                    | cons b2 t2 =>
                        cases t2 with
                        | nil =>
                            have hval : twScanFrom (b :: b1 :: b2 :: []) base found nc =
                                ⟨found, false, nc, 18446744073709551615⟩ := by
                              conv => lhs; rw [twScanFrom.eq_def]
                              simp [twScanFrom_nil, h1, h2, h3, h4]
                            rw [hval]
                            refine ⟨?_, ?_, ?_⟩ <;> simp
                        | cons b3 t3 =>
                            rw [twScanFrom_four (b0 := b) (b1 := b1) (b2 := b2)
                              (b3 := b3) (t := t3) (by omega) h2 (by omega) h4]
                            by_cases hsur : IsSurrogateCp (cp4 b b1 b2 b3)
                            · rw [if_pos hsur]
                              refine ⟨?_, ?_, ?_⟩ <;> simp
                            · rw [if_neg hsur]
                              by_cases hnc : IsNoncharacter (cp4 b b1 b2 b3) = true
                              · rw [if_pos hnc]
                                by_cases hfnd : found = true
                                · rw [if_pos hfnd]
                                  have hlt : t3.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  exact ih t3.length hlt t3 rfl (base + 4) found nc
                                · rw [if_neg hfnd]
                                  have hlt : t3.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  have hi := ih t3.length hlt t3 rfl (base + 4) true base
                                  refine ⟨?_, ?_, ?_⟩
                                  · intro h; exact absurd h hfnd
                                  · intro hb
                                    have hn : (twScanFrom t3 (base + 4) true base).nonchar = true :=
                                      (hi.1 rfl).1
                                    rw [hn] at hb
                                    exact absurd hb (by simp)
                                  · exact hi.2.2
                              · rw [if_neg hnc]
                                have hlt : t3.length < n := by
                                  simp only [List.length_cons] at hlen ⊢; omega
                                exact ih t3.length hlt t3 rfl (base + 4) found nc
              · have h5 : 0xF5 ≤ b := by omega
                rw [twScanFrom_five (b0 := b) (t := t) h5]
                have hlt : t.length < n := by
                  simp only [List.length_cons] at hlen ⊢; omega
                exact ih t.length hlt t rfl (base + 1) found nc
  intro bs base found nc
  exact key bs.length bs rfl base found nc

/-- A recorded noncharacter keeps the flag set. -/
theorem twScanFrom_found (bs : List Nat) (base : Nat) (found : Bool) (nc : Nat) :
    found = true → (twScanFrom bs base found nc).nonchar = true :=
  fun h => ((twScanFrom_state bs base found nc).1 h).1

/-- The recorded indices lie inside the scanned prefix, given the entry
invariant that a previously found noncharacter's index is below the base. -/
theorem twScanFrom_bounds : ∀ (bs : List Nat) (base : Nat) (found : Bool) (nc : Nat),
    (found = true → nc < base) →
    ((twScanFrom bs base found nc).nonchar = true →
      (twScanFrom bs base found nc).nc < base + bs.length) ∧
    ((twScanFrom bs base found nc).surrogate = true →
      (twScanFrom bs base found nc).sur < base + bs.length) := by
  have key : ∀ n, ∀ bs : List Nat, bs.length = n →
      ∀ base found nc, (found = true → nc < base) →
      ((twScanFrom bs base found nc).nonchar = true →
        (twScanFrom bs base found nc).nc < base + bs.length) ∧
      ((twScanFrom bs base found nc).surrogate = true →
        (twScanFrom bs base found nc).sur < base + bs.length) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro bs hlen base found nc hf
      cases bs with
      | nil =>
          rw [twScanFrom_nil]
          constructor
          · intro h
            have := hf h
            omega
          · intro h
            exact absurd h (by simp)
      | cons b t =>
        by_cases h1 : b < 0xED
        · rw [twScanFrom_skip (b := b) (t := t) h1]
          have hlt : t.length < n := by simp only [List.length_cons] at hlen ⊢; omega
          have hb := ih t.length hlt t rfl (base + 1) found nc
            (fun h => by have := hf h; omega)
          constructor
          · intro h
            have := hb.1 h
            simp only [List.length_cons] at *
            omega
          · intro h
            have := hb.2 h
            simp only [List.length_cons] at *
            omega
        · by_cases h2 : b = 0xED
          · subst h2
            cases t with
            | nil =>
                have hval : twScanFrom (0xED :: []) base found nc =
                    ⟨found, false, nc, 18446744073709551615⟩ := by
                  conv => lhs; rw [twScanFrom.eq_def]
                  simp [twScanFrom_nil]
                rw [hval]
                constructor
                · intro h
                  have := hf h
                  simp only [List.length_cons]
                  omega
                · intro h
                  exact absurd h (by simp)
            | cons b1 t1 =>
                by_cases hs : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF
                · rw [twScanFrom_ed_sur (b1 := b1) (t := t1) hs.1 hs.2]
                  constructor
                  · intro h
                    have := hf h
                    simp only [List.length_cons]
                    omega
                  · intro h
                    simp only [List.length_cons]
                    omega
                · rw [twScanFrom_ed_nosur (b1 := b1) (t := t1) hs]
                  cases t1 with
                  | nil =>
                      simp only [List.drop, twScanFrom_nil]
                      constructor
                      · intro h
                        have := hf h
                        simp only [List.length_cons]
                        omega
                      · intro h
                        exact absurd h (by simp)
                  | cons a t1' =>
                      have hlt : t1'.length < n := by
                        simp only [List.length_cons] at hlen ⊢; omega
                      have hb := ih t1'.length hlt t1' rfl (base + 3) found nc
                        (fun h => by have := hf h; omega)
                      simp only [List.drop_succ_cons, List.drop_zero] at *
                      constructor
                      · intro h
                        have := hb.1 h
                        simp only [List.length_cons] at *
                        omega
                      · intro h
                        have := hb.2 h
                        simp only [List.length_cons] at *
                        omega
          · by_cases h3 : b < 0xF0
            · cases t with
              | nil =>
                  have hval : twScanFrom (b :: []) base found nc =
                      ⟨found, false, nc, 18446744073709551615⟩ := by
                    conv => lhs; rw [twScanFrom.eq_def]
                    simp [twScanFrom_nil, h1, h2, h3]
                  rw [hval]
                  constructor
                  · intro h
                    have := hf h
                    simp only [List.length_cons]
                    omega
                  · intro h
                    exact absurd h (by simp)
              | cons b1 t1 =>
                  cases t1 with
                  | nil =>
                      have hval : twScanFrom (b :: b1 :: []) base found nc =
                          ⟨found, false, nc, 18446744073709551615⟩ := by
                        conv => lhs; rw [twScanFrom.eq_def]
                        simp [twScanFrom_nil, h1, h2, h3]
                      rw [hval]
                      constructor
                      · intro h
                        have := hf h
                        simp only [List.length_cons]
                        omega
                      · intro h
                        exact absurd h (by simp)
                  | cons b2 t2 =>
                      rw [twScanFrom_three (b0 := b) (b1 := b1) (b2 := b2) (t := t2)
                        (by omega) h2 h3]
                      by_cases hnc : IsNoncharacter (cp3 b b1 b2) = true
                      · rw [if_pos hnc]
                        by_cases hfnd : found = true
                        · rw [if_pos hfnd]
                          have hlt : t2.length < n := by
                            simp only [List.length_cons] at hlen ⊢; omega
                          have hb := ih t2.length hlt t2 rfl (base + 3) found nc
                            (fun h => by have := hf h; omega)
                          constructor
                          · intro h
                            have := hb.1 h
                            simp only [List.length_cons] at *
                            omega
                          · intro h
                            have := hb.2 h
                            simp only [List.length_cons] at *
                            omega
                        · rw [if_neg hfnd]
                          have hlt : t2.length < n := by
                            simp only [List.length_cons] at hlen ⊢; omega
                          have hb := ih t2.length hlt t2 rfl (base + 3) true base
                            (fun _ => by omega)
                          constructor
                          · intro h
                            have := hb.1 h
                            simp only [List.length_cons] at *
                            omega
                          · intro h
                            have := hb.2 h
                            simp only [List.length_cons] at *
                            omega
                      · rw [if_neg hnc]
                        have hlt : t2.length < n := by
                          simp only [List.length_cons] at hlen ⊢; omega
                        have hb := ih t2.length hlt t2 rfl (base + 3) found nc
                          (fun h => by have := hf h; omega)
                        constructor
                        · intro h
                          have := hb.1 h
                          simp only [List.length_cons] at *
                          omega
                        · intro h
                          have := hb.2 h
                          simp only [List.length_cons] at *
                          omega
            · by_cases h4 : b < 0xF5
              · cases t with
                | nil =>
                    have hval : twScanFrom (b :: []) base found nc =
                        ⟨found, false, nc, 18446744073709551615⟩ := by
                      conv => lhs; rw [twScanFrom.eq_def]
                      simp [twScanFrom_nil, h1, h2, h3, h4]
                    rw [hval]
                    constructor
                    · intro h
                      have := hf h
                      simp only [List.length_cons]
                      omega
                    · intro h
                      exact absurd h (by simp)
                | cons b1 t1 =>
                    cases t1 with
                    | nil =>
                        have hval : twScanFrom (b :: b1 :: []) base found nc =
                            ⟨found, false, nc, 18446744073709551615⟩ := by
                          conv => lhs; rw [twScanFrom.eq_def]
                          simp [twScanFrom_nil, h1, h2, h3, h4]
                        rw [hval]
                        constructor
                        · intro h
                          have := hf h
                          simp only [List.length_cons]
                          omega
                        · intro h
                          exact absurd h (by simp)
                    | cons b2 t2 =>
                        cases t2 with
                        | nil =>
                            have hval : twScanFrom (b :: b1 :: b2 :: []) base found nc =
                                ⟨found, false, nc, 18446744073709551615⟩ := by
                              conv => lhs; rw [twScanFrom.eq_def]
                              simp [twScanFrom_nil, h1, h2, h3, h4]
                            rw [hval]
                            constructor
                            · intro h
                              have := hf h
                              simp only [List.length_cons]
                              omega
                            · intro h
                              exact absurd h (by simp)
                        | cons b3 t3 =>
                            rw [twScanFrom_four (b0 := b) (b1 := b1) (b2 := b2)
                              (b3 := b3) (t := t3) (by omega) h2 (by omega) h4]
                            by_cases hsur : IsSurrogateCp (cp4 b b1 b2 b3)
                            · rw [if_pos hsur]
                              constructor
                              · intro h
                                have := hf h
                                simp only [List.length_cons]
                                omega
                              · intro h
                                simp only [List.length_cons]
                                omega
                            · rw [if_neg hsur]
                              by_cases hnc : IsNoncharacter (cp4 b b1 b2 b3) = true
                              · rw [if_pos hnc]
                                by_cases hfnd : found = true
                                · rw [if_pos hfnd]
                                  have hlt : t3.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  have hb := ih t3.length hlt t3 rfl (base + 4) found nc
                                    (fun h => by have := hf h; omega)
                                  constructor
                                  · intro h
                                    have := hb.1 h
                                    simp only [List.length_cons] at *
                                    omega
                                  · intro h
                                    have := hb.2 h
                                    simp only [List.length_cons] at *
                                    omega
                                · rw [if_neg hfnd]
                                  have hlt : t3.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  have hb := ih t3.length hlt t3 rfl (base + 4) true base
                                    (fun _ => by omega)
                                  constructor
                                  · intro h
                                    have := hb.1 h
                                    simp only [List.length_cons] at *
                                    omega
                                  · intro h
                                    have := hb.2 h
                                    simp only [List.length_cons] at *
                                    omega
                              · rw [if_neg hnc]
                                have hlt : t3.length < n := by
                                  simp only [List.length_cons] at hlen ⊢; omega
                                have hb := ih t3.length hlt t3 rfl (base + 4) found nc
                                  (fun h => by have := hf h; omega)
                                constructor
                                · intro h
                                  have := hb.1 h
                                  simp only [List.length_cons] at *
                                  omega
                                · intro h
                                  have := hb.2 h
                                  simp only [List.length_cons] at *
                                  omega
              · have h5 : 0xF5 ≤ b := by omega
                rw [twScanFrom_five (b0 := b) (t := t) h5]
                have hlt : t.length < n := by
                  simp only [List.length_cons] at hlen ⊢; omega
                have hb := ih t.length hlt t rfl (base + 1) found nc
                  (fun h => by have := hf h; omega)
                constructor
                · intro h
                  have := hb.1 h
                  simp only [List.length_cons] at *
                  omega
                · intro h
                  have := hb.2 h
                  simp only [List.length_cons] at *
                  omega
  intro bs base found nc hf
  exact key bs.length bs rfl base found nc hf

/-- When both flags are set, the noncharacter was recorded before the
surrogate. -/
theorem twScanFrom_order : ∀ (bs : List Nat) (base : Nat) (found : Bool) (nc : Nat),
    (found = true → nc < base) →
    (twScanFrom bs base found nc).nonchar = true →
    (twScanFrom bs base found nc).surrogate = true →
    (twScanFrom bs base found nc).nc < (twScanFrom bs base found nc).sur := by
  have key : ∀ n, ∀ bs : List Nat, bs.length = n →
      ∀ base found nc, (found = true → nc < base) →
      (twScanFrom bs base found nc).nonchar = true →
      (twScanFrom bs base found nc).surrogate = true →
      (twScanFrom bs base found nc).nc < (twScanFrom bs base found nc).sur := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro bs hlen base found nc hf hnc hsur
      cases bs with
      | nil =>
          simp [twScanFrom_nil] at hsur
      | cons b t =>
        by_cases h1 : b < 0xED
        · rw [twScanFrom_skip (b := b) (t := t) h1] at hnc hsur ⊢
          have hlt : t.length < n := by simp only [List.length_cons] at hlen ⊢; omega
          exact ih t.length hlt t rfl (base + 1) found nc
            (fun h => by have := hf h; omega) hnc hsur
        · by_cases h2 : b = 0xED
          · subst h2
            cases t with
            | nil =>
                have hval : twScanFrom (0xED :: []) base found nc =
                    ⟨found, false, nc, 18446744073709551615⟩ := by
                  conv => lhs; rw [twScanFrom.eq_def]
                  simp [twScanFrom_nil]
                rw [hval] at hsur
                simp at hsur
            | cons b1 t1 =>
                by_cases hs : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF
                · rw [twScanFrom_ed_sur (b1 := b1) (t := t1) hs.1 hs.2] at hnc ⊢
                  exact hf hnc
                · rw [twScanFrom_ed_nosur (b1 := b1) (t := t1) hs] at hnc hsur ⊢
                  cases t1 with
                  | nil =>
                      simp only [List.drop, twScanFrom_nil] at hsur
                      simp at hsur
                  | cons a t1' =>
                      have hlt : t1'.length < n := by
                        simp only [List.length_cons] at hlen ⊢; omega
                      simp only [List.drop_succ_cons, List.drop_zero] at *
                      exact ih t1'.length hlt t1' rfl (base + 3) found nc
                        (fun h => by have := hf h; omega) hnc hsur
          · by_cases h3 : b < 0xF0
            · cases t with
              | nil =>
                  have hval : twScanFrom (b :: []) base found nc =
                      ⟨found, false, nc, 18446744073709551615⟩ := by
                    conv => lhs; rw [twScanFrom.eq_def]
                    simp [twScanFrom_nil, h1, h2, h3]
                  rw [hval] at hsur
                  simp at hsur
              | cons b1 t1 =>
                  cases t1 with
                  | nil =>
                      have hval : twScanFrom (b :: b1 :: []) base found nc =
                          ⟨found, false, nc, 18446744073709551615⟩ := by
                        conv => lhs; rw [twScanFrom.eq_def]
                        simp [twScanFrom_nil, h1, h2, h3]
                      rw [hval] at hsur
                      simp at hsur
                  | cons b2 t2 =>
                      rw [twScanFrom_three (b0 := b) (b1 := b1) (b2 := b2) (t := t2)
                        (by omega) h2 h3] at hnc hsur ⊢
                      by_cases hnon : IsNoncharacter (cp3 b b1 b2) = true
                      · rw [if_pos hnon] at hnc hsur ⊢
                        by_cases hfnd : found = true
                        · rw [if_pos hfnd] at hnc hsur ⊢
                          have hlt : t2.length < n := by
                            simp only [List.length_cons] at hlen ⊢; omega
                          exact ih t2.length hlt t2 rfl (base + 3) found nc
                            (fun h => by have := hf h; omega) hnc hsur
                        · rw [if_neg hfnd] at hnc hsur ⊢
                          have hlt : t2.length < n := by
                            simp only [List.length_cons] at hlen ⊢; omega
                          exact ih t2.length hlt t2 rfl (base + 3) true base
                            (fun _ => by omega) hnc hsur
                      · rw [if_neg hnon] at hnc hsur ⊢
                        have hlt : t2.length < n := by
                          simp only [List.length_cons] at hlen ⊢; omega
                        exact ih t2.length hlt t2 rfl (base + 3) found nc
                          (fun h => by have := hf h; omega) hnc hsur
            · by_cases h4 : b < 0xF5
              · cases t with
                | nil =>
                    have hval : twScanFrom (b :: []) base found nc =
                        ⟨found, false, nc, 18446744073709551615⟩ := by
                      conv => lhs; rw [twScanFrom.eq_def]
                      simp [twScanFrom_nil, h1, h2, h3, h4]
                    rw [hval] at hsur
                    simp at hsur
                | cons b1 t1 =>
                    cases t1 with
                    | nil =>
                        have hval : twScanFrom (b :: b1 :: []) base found nc =
                            ⟨found, false, nc, 18446744073709551615⟩ := by
                          conv => lhs; rw [twScanFrom.eq_def]
                          simp [twScanFrom_nil, h1, h2, h3, h4]
                        rw [hval] at hsur
                        simp at hsur
                    | cons b2 t2 =>
                        cases t2 with
                        | nil =>
                            have hval : twScanFrom (b :: b1 :: b2 :: []) base found nc =
                                ⟨found, false, nc, 18446744073709551615⟩ := by
                              conv => lhs; rw [twScanFrom.eq_def]
                              simp [twScanFrom_nil, h1, h2, h3, h4]
                            rw [hval] at hsur
                            simp at hsur
                        | cons b3 t3 =>
                            rw [twScanFrom_four (b0 := b) (b1 := b1) (b2 := b2)
                              (b3 := b3) (t := t3) (by omega) h2 (by omega) h4]
                              at hnc hsur ⊢
                            by_cases hsurp : IsSurrogateCp (cp4 b b1 b2 b3)
                            · rw [if_pos hsurp] at hnc hsur ⊢
                              exact hf hnc
                            · rw [if_neg hsurp] at hnc hsur ⊢
                              by_cases hnon : IsNoncharacter (cp4 b b1 b2 b3) = true
                              · rw [if_pos hnon] at hnc hsur ⊢
                                by_cases hfnd : found = true
                                · rw [if_pos hfnd] at hnc hsur ⊢
                                  have hlt : t3.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  exact ih t3.length hlt t3 rfl (base + 4) found nc
                                    (fun h => by have := hf h; omega) hnc hsur
                                · rw [if_neg hfnd] at hnc hsur ⊢
                                  have hlt : t3.length < n := by
                                    simp only [List.length_cons] at hlen ⊢; omega
                                  exact ih t3.length hlt t3 rfl (base + 4) true base
                                    (fun _ => by omega) hnc hsur
                              · rw [if_neg hnon] at hnc hsur ⊢
                                have hlt : t3.length < n := by
                                  simp only [List.length_cons] at hlen ⊢; omega
                                exact ih t3.length hlt t3 rfl (base + 4) found nc
                                  (fun h => by have := hf h; omega) hnc hsur
              · have h5 : 0xF5 ≤ b := by omega
                rw [twScanFrom_five (b0 := b) (t := t) h5] at hnc hsur ⊢
                have hlt : t.length < n := by
                  simp only [List.length_cons] at hlen ⊢; omega
                exact ih t.length hlt t rfl (base + 1) found nc
                  (fun h => by have := hf h; omega) hnc hsur
  intro bs base found nc hf hnc hsur
  exact key bs.length bs rfl base found nc hf hnc hsur

/-! ## Per-unit policy lemmas -/

/-- A code point below U+FDD0 is not a noncharacter. -/
theorem isNoncharacter_false_of_lt {n : Nat} (h : n < 0xFDD0) :
    IsNoncharacter n = false := by
  unfold IsNoncharacter
  have h1 : ¬ 0xFDD0 ≤ n := by omega
  have hmod : n % 0x10000 = n := Nat.mod_eq_of_lt (by omega)
  have h2 : n ≠ 0xFFFE := by omega
  have h3 : n ≠ 0xFFFF := by omega
  simp [h1, hmod, h2, h3]

theorem twScanFrom_valid_two {b cp : Nat} {rest : List Nat} {base : Nat}
    {found : Bool} {nc : Nat} (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 2) :
    twScanFrom (b :: rest) base found nc = twScanFrom (rest.drop 1) (base + 2) found nc := by
  obtain ⟨b1, rest1, rfl, hb1, hb2, h1a, h1b, hcp⟩ := rawUnit_ok_two_shape hb hu
  rw [twScanFrom_skip (by omega), twScanFrom_skip (by omega)]
  simp

theorem twScanFrom_valid_three {b cp : Nat} {rest : List Nat} {base : Nat}
    {found : Bool} {nc : Nat} (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 3)
    (hnc : IsNoncharacter cp = false) :
    twScanFrom (b :: rest) base found nc = twScanFrom (rest.drop 2) (base + 3) found nc := by
  rcases rawUnit_ok_three_shape hb hu with
    ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
    ⟨hb1, hb2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
    ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
    ⟨hb1, hb2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩
  · rw [twScanFrom_skip (by omega), twScanFrom_skip (by omega),
      twScanFrom_skip (by omega)]
    simp
  · rw [twScanFrom_skip (by omega), twScanFrom_skip (by omega),
      twScanFrom_skip (by omega)]
    simp
  · have h : ¬ (0xA0 ≤ b1 ∧ b1 ≤ 0xBF) := by omega
    rw [twScanFrom_ed_nosur (t := b2 :: rest2) h]
    simp
  · have hcp3 : cp3 b b1 b2 = cp := by
      unfold cp3
      exact hcp.symm
    rw [twScanFrom_three (by omega) (by omega) (by omega),
      if_neg (by rw [hcp3]; simp [hnc])]
    simp

theorem twScanFrom_valid_four {b cp : Nat} {rest : List Nat} {base : Nat}
    {found : Bool} {nc : Nat} (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 4)
    (hnc : IsNoncharacter cp = false) :
    twScanFrom (b :: rest) base found nc = twScanFrom (rest.drop 3) (base + 4) found nc := by
  obtain ⟨hmax, hsur, -⟩ := rawUnit_ok_cp_bounds hb hu
  rcases rawUnit_ok_four_shape hb hu with
    ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
    ⟨hb1, hb2, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
    ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
  · have hcp4 : cp4 0xF0 b1 b2 b3 = cp := by
      unfold cp4
      omega
    have hns : ¬ IsSurrogateCp (cp4 0xF0 b1 b2 b3) := by rw [hcp4]; exact hsur
    rw [twScanFrom_four (by omega) (by omega) (by omega) (by omega),
      if_neg hns, if_neg (by rw [hcp4]; simp [hnc])]
    simp
  · have hcp4 : cp4 b b1 b2 b3 = cp := by
      unfold cp4
      exact hcp.symm
    have hns : ¬ IsSurrogateCp (cp4 b b1 b2 b3) := by rw [hcp4]; exact hsur
    rw [twScanFrom_four (by omega) (by omega) (by omega) (by omega),
      if_neg hns, if_neg (by rw [hcp4]; simp [hnc])]
    simp
  · have hcp4 : cp4 0xF4 b1 b2 b3 = cp := by
      unfold cp4
      omega
    have hns : ¬ IsSurrogateCp (cp4 0xF4 b1 b2 b3) := by rw [hcp4]; exact hsur
    rw [twScanFrom_four (by omega) (by omega) (by omega) (by omega),
      if_neg hns, if_neg (by rw [hcp4]; simp [hnc])]
    simp

/-- A valid three-byte unit whose code point is a noncharacter records it at
the unit's position. -/
theorem twScanFrom_valid_three_noncharacter {b cp : Nat} {rest : List Nat}
    {base : Nat} {nc : Nat} (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 3)
    (hnc : IsNoncharacter cp = true) :
    (twScanFrom (b :: rest) base false nc).nonchar = true ∧
    (twScanFrom (b :: rest) base false nc).nc = base := by
  rcases rawUnit_ok_three_shape hb hu with
    ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
    ⟨hb1, hb2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
    ⟨rfl, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩ |
    ⟨hb1, hb2, b1, b2, rest2, rfl, h1a, h1b, h2a, h2b, hcp⟩
  · have hfalse : IsNoncharacter cp = false := by
      apply isNoncharacter_false_of_lt
      rw [hcp]
      omega
    rw [hfalse] at hnc
    simp at hnc
  · have hfalse : IsNoncharacter cp = false := by
      apply isNoncharacter_false_of_lt
      rw [hcp]
      omega
    rw [hfalse] at hnc
    simp at hnc
  · have hfalse : IsNoncharacter cp = false := by
      apply isNoncharacter_false_of_lt
      rw [hcp]
      omega
    rw [hfalse] at hnc
    simp at hnc
  · have hcp3 : cp3 b b1 b2 = cp := by
      unfold cp3
      exact hcp.symm
    rw [twScanFrom_three (b0 := b) (b1 := b1) (b2 := b2) (t := rest2)
      (by omega) (by omega) (by omega)]
    rw [if_pos (by rw [hcp3]; exact hnc)]
    rw [if_neg (by decide : ¬ ((false : Bool) = true))]
    exact (twScanFrom_state rest2 (base + 3) true base).1 rfl

/-- The noncharacter-true form for an arbitrary entry flag. -/
theorem twScanFrom_valid_three_noncharacter_true {b cp : Nat} {rest : List Nat}
    {base : Nat} {found : Bool} {nc : Nat} (hb : ¬ b < 0x80)
    (hu : rawUnit b rest = .ok cp 3) (hnc : IsNoncharacter cp = true) :
    (twScanFrom (b :: rest) base found nc).nonchar = true := by
  by_cases hf : found = true
  · have := (twScanFrom_state (b :: rest) base true nc).1 rfl
    simpa [hf] using this.1
  · have hff : found = false := by cases found <;> simp_all
    have := (twScanFrom_valid_three_noncharacter (base := base) (nc := nc)
      hb hu hnc).1
    simpa [hff] using this

/-- A valid four-byte unit whose code point is a noncharacter records it at
the unit's position. -/
theorem twScanFrom_valid_four_noncharacter {b cp : Nat} {rest : List Nat}
    {base : Nat} {nc : Nat} (hb : ¬ b < 0x80) (hu : rawUnit b rest = .ok cp 4)
    (hnc : IsNoncharacter cp = true) :
    (twScanFrom (b :: rest) base false nc).nonchar = true ∧
    (twScanFrom (b :: rest) base false nc).nc = base := by
  obtain ⟨hmax, hsur, -⟩ := rawUnit_ok_cp_bounds hb hu
  rcases rawUnit_ok_four_shape hb hu with
    ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
    ⟨hb1, hb2, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩ |
    ⟨rfl, b1, b2, b3, rest3, rfl, h1a, h1b, h2a, h2b, h3a, h3b, hcp⟩
  · have hcp4 : cp4 0xF0 b1 b2 b3 = cp := by unfold cp4; omega
    have hns : ¬ IsSurrogateCp (cp4 0xF0 b1 b2 b3) := by rw [hcp4]; exact hsur
    rw [twScanFrom_four (b0 := 0xF0) (b1 := b1) (b2 := b2) (b3 := b3) (t := rest3)
      (by omega) (by omega) (by omega) (by omega)]
    rw [if_neg hns, if_pos (by rw [hcp4]; exact hnc)]
    rw [if_neg (by decide : ¬ ((false : Bool) = true))]
    exact (twScanFrom_state rest3 (base + 4) true base).1 rfl
  · have hcp4 : cp4 b b1 b2 b3 = cp := by unfold cp4; exact hcp.symm
    have hns : ¬ IsSurrogateCp (cp4 b b1 b2 b3) := by rw [hcp4]; exact hsur
    rw [twScanFrom_four (b0 := b) (b1 := b1) (b2 := b2) (b3 := b3) (t := rest3)
      (by omega) (by omega) (by omega) (by omega)]
    rw [if_neg hns, if_pos (by rw [hcp4]; exact hnc)]
    rw [if_neg (by decide : ¬ ((false : Bool) = true))]
    exact (twScanFrom_state rest3 (base + 4) true base).1 rfl
  · have hcp4 : cp4 0xF4 b1 b2 b3 = cp := by unfold cp4; omega
    have hns : ¬ IsSurrogateCp (cp4 0xF4 b1 b2 b3) := by rw [hcp4]; exact hsur
    rw [twScanFrom_four (b0 := 0xF4) (b1 := b1) (b2 := b2) (b3 := b3) (t := rest3)
      (by omega) (by omega) (by omega) (by omega)]
    rw [if_neg hns, if_pos (by rw [hcp4]; exact hnc)]
    rw [if_neg (by decide : ¬ ((false : Bool) = true))]
    exact (twScanFrom_state rest3 (base + 4) true base).1 rfl

/-- The noncharacter-true form for an arbitrary entry flag. -/
theorem twScanFrom_valid_four_noncharacter_true {b cp : Nat} {rest : List Nat}
    {base : Nat} {found : Bool} {nc : Nat} (hb : ¬ b < 0x80)
    (hu : rawUnit b rest = .ok cp 4) (hnc : IsNoncharacter cp = true) :
    (twScanFrom (b :: rest) base found nc).nonchar = true := by
  by_cases hf : found = true
  · have := (twScanFrom_state (b :: rest) base true nc).1 rfl
    simpa [hf] using this.1
  · have hff : found = false := by cases found <;> simp_all
    have := (twScanFrom_valid_four_noncharacter (base := base) (nc := nc)
      hb hu hnc).1
    simpa [hff] using this

/-! ## The output-shape contract -/

/-- The model's output matches `BodyScanPost`'s value shapes. -/
theorem twBodyScan_post {bs : List Nat} (_hlen : bs.length < 2 ^ 64) :
    (twBodyScan bs).flags ≤ 3 ∧
    ((twBodyScan bs).flags % 2 = 1 → (twBodyScan bs).nc < bs.length) ∧
    ((twBodyScan bs).flags % 2 = 0 → (twBodyScan bs).nc = 0) ∧
    ((twBodyScan bs).flags % 4 < 2 → (twBodyScan bs).sur = 18446744073709551615) ∧
    ((twBodyScan bs).flags % 4 ≥ 2 → (twBodyScan bs).sur < bs.length) ∧
    ((twBodyScan bs).flags = 3 → (twBodyScan bs).nc < (twBodyScan bs).sur) := by
  have hb := twScanFrom_bounds bs 0 false 0 (by simp)
  obtain ⟨hbnc, hbsur⟩ := hb
  obtain ⟨-, hnc0, hsur0⟩ := twScanFrom_state bs 0 false 0
  by_cases hnc : (twScanFrom bs 0 false 0).nonchar = true
  · by_cases hsur : (twScanFrom bs 0 false 0).surrogate = true
    · have hf3 : (twBodyScan bs).flags = 3 := by
        simp [twBodyScan, TwScan.flags, hnc, hsur]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; simpa [twBodyScan] using hbnc hnc
      · intro h; rw [hf3] at h; exact absurd h (by decide)
      · intro h; rw [hf3] at h; exact absurd h (by decide)
      · intro _; simpa [twBodyScan] using hbsur hsur
      · intro _
        simpa [twBodyScan] using twScanFrom_order bs 0 false 0 (by simp) hnc hsur
    · have hsf : (twScanFrom bs 0 false 0).surrogate = false := by
        cases h : (twScanFrom bs 0 false 0).surrogate <;> simp_all
      have hf1 : (twBodyScan bs).flags = 1 := by
        simp [twBodyScan, TwScan.flags, hnc, hsf]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; simpa [twBodyScan] using hbnc hnc
      · intro h; rw [hf1] at h; exact absurd h (by decide)
      · intro _; simpa [twBodyScan] using hsur0 hsf
      · intro h; rw [hf1] at h; exact absurd h (by decide)
      · intro h; rw [hf1] at h; exact absurd h (by decide)
  · have hnf : (twScanFrom bs 0 false 0).nonchar = false := by
      cases h : (twScanFrom bs 0 false 0).nonchar <;> simp_all
    by_cases hsur : (twScanFrom bs 0 false 0).surrogate = true
    · have hf2 : (twBodyScan bs).flags = 2 := by
        simp [twBodyScan, TwScan.flags, hnf, hsur]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [hf2] at h; exact absurd h (by decide)
      · intro _; simpa [twBodyScan] using hnc0 hnf
      · intro h; rw [hf2] at h; exact absurd h (by decide)
      · intro _; simpa [twBodyScan] using hbsur hsur
      · intro h; rw [hf2] at h; exact absurd h (by decide)
    · have hsf : (twScanFrom bs 0 false 0).surrogate = false := by
        cases h : (twScanFrom bs 0 false 0).surrogate <;> simp_all
      have hf0 : (twBodyScan bs).flags = 0 := by
        simp [twBodyScan, TwScan.flags, hnf, hsf]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [hf0] at h; exact absurd h (by decide)
      · intro _; simpa [twBodyScan] using hnc0 hnf
      · intro _; simpa [twBodyScan] using hsur0 hsf
      · intro h; rw [hf0] at h; exact absurd h (by decide)
      · intro h; rw [hf0] at h; exact absurd h (by decide)

/-! ## Witnesses -/

example : twBodyScan [0xED, 0xA0, 0x80] = ⟨false, true, 0, 0⟩ := by
  unfold twBodyScan
  rw [twScanFrom_ed_sur (by decide) (by decide)]

example : twBodyScan [0xEF, 0xBF, 0xBE] = ⟨true, false, 0, 18446744073709551615⟩ := by
  unfold twBodyScan
  rw [twScanFrom_three (by decide) (by decide) (by decide)]
  simp [cp3, IsNoncharacter, twScanFrom_nil]

example : twBodyScan [0xEE, 0x8F, 0xBF, 0x7E] =
    ⟨false, false, 0, 18446744073709551615⟩ := by
  unfold twBodyScan
  rw [twScanFrom_three (by decide) (by decide) (by decide)]
  simp [cp3, IsNoncharacter, twScanFrom_nil]
  rw [twScanFrom_skip (b := 0x7E) (t := []) (by decide)]
  simp [twScanFrom_nil]

example : twBodyScan [0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBE] =
    ⟨true, false, 3, 18446744073709551615⟩ := by
  unfold twBodyScan
  rw [twScanFrom_three (by decide) (by decide) (by decide)]
  rw [if_neg (by simp [cp3, IsNoncharacter])]
  rw [twScanFrom_three (by decide) (by decide) (by decide)]
  simp [cp3, IsNoncharacter, twScanFrom_nil]

example : twBodyScan [0xF0, 0x9F, 0xBF, 0xBE] =
    ⟨true, false, 0, 18446744073709551615⟩ := by
  unfold twBodyScan
  rw [twScanFrom_four (by decide) (by decide) (by decide) (by decide)]
  simp [cp4, IsSurrogateCp, IsNoncharacter, twScanFrom_nil]

/-! ## Divergence witnesses -/

/-- A raw surrogate encoding is `.badUTF8` to the reference scanner and a
surrogate to the policy scan: the two decisions agree on refusal, and disagree
only on the finer reason/offset, which the raw contract leaves diagnostic. -/
theorem divergence_raw_surrogate_reason :
    rawVerdictFrom [0xED, 0xA0, 0x80] 0 = some (.badUTF8, 0) ∧
    (twBodyScan [0xED, 0xA0, 0x80]).surrogate = true ∧
    (twBodyScan [0xED, 0xA0, 0x80]).sur = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rawVerdictFrom_badUTF8 (b := 0xED) (rest := [0xA0, 0x80]) (p := 0)
      (by decide) (by decide)]
  · unfold twBodyScan
    rw [twScanFrom_ed_sur (by decide) (by decide)]
  · unfold twBodyScan
    rw [twScanFrom_ed_sur (by decide) (by decide)]

/-- An overlong four-byte surrogate reading: invalid UTF-8 to the reference,
flagged as a surrogate by the policy scan. -/
theorem divergence_overlong_surrogate :
    rawVerdictFrom [0xF0, 0x8D, 0xA0, 0x80] 0 = some (.badUTF8, 0) ∧
    (twBodyScan [0xF0, 0x8D, 0xA0, 0x80]).surrogate = true := by
  refine ⟨?_, ?_⟩
  · rw [rawVerdictFrom_badUTF8 (b := 0xF0) (rest := [0x8D, 0xA0, 0x80]) (p := 0)
      (by decide) (by decide)]
  · unfold twBodyScan
    rw [twScanFrom_four (by decide) (by decide) (by decide) (by decide)]
    simp [cp4, IsSurrogateCp, IsNoncharacter]

/-- An overlong four-byte noncharacter reading: invalid UTF-8 to the reference,
flagged as a noncharacter by the policy scan. -/
theorem divergence_overlong_noncharacter :
    rawVerdictFrom [0xF0, 0x8F, 0xBF, 0xBE] 0 = some (.badUTF8, 0) ∧
    (twBodyScan [0xF0, 0x8F, 0xBF, 0xBE]).nonchar = true := by
  refine ⟨?_, ?_⟩
  · rw [rawVerdictFrom_badUTF8 (b := 0xF0) (rest := [0x8F, 0xBF, 0xBE]) (p := 0)
      (by decide) (by decide)]
  · unfold twBodyScan
    rw [twScanFrom_four (by decide) (by decide) (by decide) (by decide)]
    simp [cp4, IsSurrogateCp, IsNoncharacter, twScanFrom_nil]

#print axioms twScanFrom_skip
#print axioms twScanFrom_nil
#print axioms twScanFrom_ed_sur
#print axioms twScanFrom_ed_nosur
#print axioms twScanFrom_three
#print axioms twScanFrom_four
#print axioms twScanFrom_five
#print axioms twScanFrom_ascii_run
#print axioms twScanFrom_esc2
#print axioms twScanFrom_esc6
#print axioms twScanFrom_esc12
#print axioms twScanFrom_state
#print axioms twScanFrom_found
#print axioms twScanFrom_bounds
#print axioms twScanFrom_order
#print axioms isNoncharacter_false_of_lt
#print axioms twScanFrom_valid_two
#print axioms twScanFrom_valid_three
#print axioms twScanFrom_valid_four
#print axioms twScanFrom_valid_three_noncharacter
#print axioms twScanFrom_valid_three_noncharacter_true
#print axioms twScanFrom_valid_four_noncharacter
#print axioms twScanFrom_valid_four_noncharacter_true
#print axioms twBodyScan_post
#print axioms divergence_raw_surrogate_reason
#print axioms divergence_overlong_surrogate
#print axioms divergence_overlong_noncharacter

end Zjson.ParserProof.StringBytes
