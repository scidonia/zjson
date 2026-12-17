/-
# Fuel adequacy for the fused parser

The fused parser's recursion is structural on a shared path fuel, and `0` is
`.exhausted`, which `fusedParseWith` maps to `badTape`.  This module proves that
the document budget never reaches that arm.

The leaves (`literalAt`, `numberAt`, `stringAt`) spend no path fuel and none of
them can return `.exhausted`; the value recursion spends one unit per value and
one per element/member tail step, and every step advances the cursor by at least
one byte.  The induction invariant is therefore two units of fuel per remaining
byte for a tail and one for a value, with the truncated subtraction
`length - i` covering a cursor that has run past the end.
-/
import Zjson.ParserProof.ModelFused.Statements
import LeanLLVM.JSON.Scan

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Generic non-exhaustion shapes -/

/-- `Step.map` preserves non-exhaustion. -/
theorem Step.map_ne_exhausted {α β : Type} (f : α → β) {s : Step α}
    (h : s ≠ .exhausted) : Step.map f s ≠ .exhausted := by
  intro hh
  cases s with
  | done a => simp [Step.map] at hh
  | bad r => simp [Step.map] at hh
  | depth o => simp [Step.map] at hh
  | exhausted => exact h rfl

/-- A `.done`/`.bad`/`.depth` case split on a non-exhausted step is itself
non-exhausted.  This is the shape every container arm has when its recursive
call is the match scrutinee. -/
theorem Step.match_done_ne {α β : Type} (X : α → β) :
    ∀ {s : Step α}, s ≠ .exhausted →
      ((match s with
        | .done t => .done (X t)
        | .bad r => .bad r
        | .depth o => .depth o
        | .exhausted => .exhausted) : Step β) ≠ .exhausted := by
  intro s
  cases s with
  | done t => intro h hh; simp at hh
  | bad r => intro h hh; simp at hh
  | depth o => intro h hh; simp at hh
  | exhausted => intro h hh; exact h rfl

/-- Either arm non-exhausted makes the conditional non-exhausted. -/
theorem Step.ite_ne_exhausted {α : Type} {p : Prop} [Decidable p] {s t : Step α}
    (hs : s ≠ .exhausted) (ht : t ≠ .exhausted) :
    (if p then s else t) ≠ .exhausted := by
  intro h
  by_cases hp : p
  · rw [if_pos hp] at h; exact hs h
  · rw [if_neg hp] at h; exact ht h

/-! ## Lookup facts -/

/-- A cursor at or past the end finds nothing. -/
private theorem getElem?_eq_none_of_le {bs : Bytes} {i : Nat} (h : bs.length ≤ i) :
    bs[i]? = none := by
  cases hb : bs[i]? with
  | none => rfl
  | some b => exact absurd (ByteString.getElem?_eq_some_iff.mp hb).1 (by omega)

/-! ## The leaves never exhaust -/

theorem literalWord_ne_exhausted (bs : Bytes) (start : Nat) (text : List UInt8)
    (v : Value) (hne : text ≠ []) :
    literalWord bs start text v hne ≠ .exhausted := by
  intro h
  unfold literalWord at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h
    · cases h

theorem literalAt_ne_exhausted (bs : Bytes) (start : Nat) :
    literalAt bs start ≠ .exhausted := by
  intro h
  unfold literalAt at h
  split at h
  · exact literalWord_ne_exhausted _ _ _ _ _ h
  · exact literalWord_ne_exhausted _ _ _ _ _ h
  · exact literalWord_ne_exhausted _ _ _ _ _ h
  · cases h

theorem hex4At_ne_exhausted (bs : Bytes) (q qpos k cp idx : Nat) :
    hex4At bs q qpos k cp idx ≠ .exhausted := by
  induction k generalizing cp idx with
  | zero =>
      intro h
      unfold hex4At at h
      cases h
  | succ k ih =>
      intro h
      unfold hex4At at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

theorem hex4LowAt_ne_exhausted (bs : Bytes) (q qpos k lo idx : Nat) :
    hex4LowAt bs q qpos k lo idx ≠ .exhausted := by
  induction k generalizing lo idx with
  | zero =>
      intro h
      unfold hex4LowAt at h
      cases h
  | succ k ih =>
      intro h
      unfold hex4LowAt at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

theorem escapeAt_ne_exhausted (bs : Bytes) (q qpos : Nat) (e : UInt8) :
    escapeAt bs q qpos e ≠ .exhausted := by
  intro h
  unfold escapeAt at h
  generalize hv : EscVal e = ev at h
  cases ev with
  | some c => cases h
  | none =>
      by_cases h75 : e = 0x75
      · simp only [if_pos h75] at h
        generalize h4 : hex4At bs q qpos 4 0 (qpos + 2) = hx at h
        cases hx with
        | done x =>
            obtain ⟨cp, next⟩ := x
            by_cases hsur : (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)
            · simp only [if_pos hsur] at h
              by_cases hlow : 0xDC00 ≤ cp
              · simp only [if_pos hlow] at h; cases h
              · simp only [if_neg hlow] at h
                generalize hb1 : bs[next]? = ob1 at h
                cases ob1 with
                | none => cases h
                | some b1 =>
                    by_cases hb1c : b1 ≠ 0x5C
                    · simp only [if_pos hb1c] at h; cases h
                    · simp only [if_neg hb1c] at h
                      generalize hb2 : bs[next + 1]? = ob2 at h
                      cases ob2 with
                      | none => cases h
                      | some b2 =>
                          by_cases hb2u : b2 ≠ 0x75
                          · simp only [if_pos hb2u] at h; cases h
                          · simp only [if_neg hb2u] at h
                            generalize h8 : hex4LowAt bs q qpos 4 0 (next + 2) = hx8 at h
                            cases hx8 with
                            | done y =>
                                obtain ⟨lo, next2⟩ := y
                                by_cases hlr : (0xDC00 ≤ lo ∧ lo ≤ 0xDFFF)
                                · simp only [if_pos hlr] at h
                                  split at h
                                  · cases h
                                  · cases h
                                · simp only [if_neg hlr] at h; cases h
                            | bad r => cases h
                            | depth o => cases h
                            | exhausted =>
                                exact False.elim
                                  (absurd h8 (hex4LowAt_ne_exhausted _ _ _ _ _ _))
            · simp only [if_neg hsur] at h
              split at h
              · cases h
              · cases h
        | bad r => cases h
        | depth o => cases h
        | exhausted =>
            exact False.elim (absurd h4 (hex4At_ne_exhausted _ _ _ _ _ _))
      · simp only [if_neg h75] at h; cases h

/-- The escape step's continuation: if `escapeAt` did not exhaust, neither does
the continuation that maps the decoded code points. -/
theorem escapeAt_match_ne (bs : Bytes) (q close fuel : Nat)
    (ih : ∀ i, decodeEscapedFrom bs q close i fuel ≠ .exhausted) :
    ∀ (s : Step (Nat × Nat)), s ≠ .exhausted →
      ((match s with
        | .done (cp, next) => Step.map (fun cs => cp :: cs)
            (decodeEscapedFrom bs q close next fuel)
        | .bad r => .bad r
        | .depth o => .depth o
        | .exhausted => .exhausted) : Step (List Nat)) ≠ .exhausted := by
  intro s
  cases s with
  | done x =>
      obtain ⟨cp, next⟩ := x
      intro h
      simpa using Step.map_ne_exhausted _ (ih next)
  | bad r => intro h; simp
  | depth o => intro h; simp
  | exhausted => intro h; exact False.elim (h rfl)

theorem decodeEscapedFrom_ne_exhausted (bs : Bytes) (q close : Nat) :
    ∀ (i fuel : Nat), decodeEscapedFrom bs q close i fuel ≠ .exhausted := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro h
      unfold decodeEscapedFrom at h
      by_cases hge : i ≥ close
      · simp only [if_pos hge] at h; cases h
      · simp only [if_neg hge] at h; cases h
  | succ fuel ih =>
      intro h
      unfold decodeEscapedFrom at h
      by_cases hge : i ≥ close
      · simp only [if_pos hge] at h; cases h
      · simp only [if_neg hge] at h
        generalize hb : bs[i]? = oc at h
        cases oc with
        | none => cases h
        | some c =>
            by_cases hctl : c < 0x20
            · simp only [if_pos hctl] at h; cases h
            · simp only [if_neg hctl] at h
              by_cases hbs : c = 0x5C
              · simp only [if_pos hbs] at h
                split at h
                · cases h
                · first
                  | exact absurd h
                      (escapeAt_match_ne bs q close fuel ih _ (escapeAt_ne_exhausted _ _ _ _))
                  | exact absurd h.symm
                      (escapeAt_match_ne bs q close fuel ih _ (escapeAt_ne_exhausted _ _ _ _))
              · simp only [if_neg hbs] at h
                by_cases h80 : c < 0x80
                · simp only [if_pos h80] at h
                  exact Step.map_ne_exhausted _ (ih (i + 1)) h
                · simp only [if_neg h80] at h
                  generalize hu : utf8Step bs i close = ou at h
                  cases ou with
                  | some y =>
                      obtain ⟨cp, k⟩ := y
                      exact Step.map_ne_exhausted _ (ih (i + k)) h
                  | none => cases h

theorem decodeEscaped_ne_exhausted (bs : Bytes) (q bodyStart close : Nat) :
    decodeEscaped bs q bodyStart close ≠ .exhausted := by
  intro h
  unfold decodeEscaped at h
  generalize hf : decodeEscapedFrom bs q close bodyStart (close - bodyStart) = sf at h
  cases sf with
  | done cs =>
      generalize hb : bodyNonchar bs bodyStart close = ob at h
      cases ob with
      | some k => cases h
      | none => cases h
  | bad r => cases h
  | depth o => cases h
  | exhausted =>
      exact False.elim (absurd hf
        (decodeEscapedFrom_ne_exhausted bs q close bodyStart (close - bodyStart)))

theorem stringAt_ne_exhausted (bs : Bytes) (q : Nat) : stringAt bs q ≠ .exhausted := by
  intro h
  unfold stringAt at h
  split at h
  · cases h
  · rename_i close hclose
    dsimp only at h
    by_cases hsp : hasSpecial bs (q + 1) close = true
    · simp only [if_pos hsp] at h
      cases hd : decodeEscaped bs q (q + 1) close with
      | done cs => simp only [hd] at h; cases h
      | bad r => simp only [hd] at h; cases h
      | depth o => simp only [hd] at h; cases h
      | exhausted =>
          exact (decodeEscaped_ne_exhausted bs q (q + 1) close) hd
    · simp only [if_neg hsp] at h
      cases hb : decodeBody bs (q + 1) close with
      | none => simp only [hb] at h; cases h
      | some cs =>
          simp only [hb] at h
          cases hn : bodyNonchar bs (q + 1) close with
          | some k => simp only [hn] at h; cases h
          | none => simp only [hn] at h; cases h

theorem numberDone_ne_exhausted (bs : Bytes) (start j : Nat) (hpos : start < j) :
    numberDone bs start j hpos ≠ .exhausted := by
  intro h
  unfold numberDone at h
  cases hb : bs[j]? with
  | none => rw [hb] at h; cases h
  | some b =>
      rw [hb] at h
      by_cases hr : isRunEnd b = true
      · simp only [if_pos hr] at h; cases h
      · simp only [if_neg hr] at h; cases h

theorem numberFinishExp_ne_exhausted (bs : Bytes) (start j : Nat) (hpos : start < j) :
    numberFinishExp bs start j hpos ≠ .exhausted := by
  intro h
  unfold numberFinishExp at h
  cases hb : bs[j]? with
  | none => rw [hb] at h; exact numberDone_ne_exhausted _ _ _ _ h
  | some e =>
      rw [hb] at h
      by_cases hexp : e = 0x65 ∨ e = 0x45
      · simp only [if_pos hexp] at h
        by_cases hsign : bs[j + 1]? = some 0x2B ∨ bs[j + 1]? = some 0x2D
        · simp only [if_pos hsign] at h
          cases hk : bs[j + 1 + 1]? with
          | none => simp only [hk] at h; cases h
          | some b =>
              simp only [hk] at h
              by_cases hd : isDigit b = true
              · simp only [if_pos hd] at h
                exact numberDone_ne_exhausted _ _ _ _ h
              · simp only [if_neg hd] at h; cases h
        · simp only [if_neg hsign] at h
          cases hk : bs[j + 1]? with
          | none => simp only [hk] at h; cases h
          | some b =>
              simp only [hk] at h
              by_cases hd : isDigit b = true
              · simp only [if_pos hd] at h
                exact numberDone_ne_exhausted _ _ _ _ h
              · simp only [if_neg hd] at h; cases h
      · simp only [if_neg hexp] at h
        exact numberDone_ne_exhausted _ _ _ _ h

theorem numberFinish_ne_exhausted (bs : Bytes) (start j : Nat) (hpos : start < j) :
    numberFinish bs start j hpos ≠ .exhausted := by
  intro h
  unfold numberFinish at h
  cases hb : bs[j]? with
  | none => rw [hb] at h; exact numberFinishExp_ne_exhausted _ _ _ _ h
  | some c =>
      rw [hb] at h
      split at h
      · cases hk : bs[j + 1]? with
        | none => simp only [hk] at h; cases h
        | some b =>
            simp only [hk] at h
            by_cases hd : isDigit b = true
            · simp only [if_pos hd] at h
              exact numberFinishExp_ne_exhausted _ _ _ _ h
            · simp only [if_neg hd] at h; cases h
      · first
        | exact numberFinishExp_ne_exhausted _ _ _ _ h
        | exact absurd h.symm (numberFinishExp_ne_exhausted _ _ _ _)

theorem numberFirst_ne_exhausted (bs : Bytes) (start j0 : Nat) (c0 : UInt8)
    (hsome : bs[j0]? = some c0) (hj : start ≤ j0) :
    numberFirst bs start j0 c0 hsome hj ≠ .exhausted := by
  intro h
  unfold numberFirst at h
  by_cases h30 : c0 = 0x30
  · simp only [if_pos h30] at h
    exact numberFinish_ne_exhausted _ _ _ _ h
  · simp only [if_neg h30] at h
    by_cases hle : (0x31 ≤ c0 ∧ c0 ≤ 0x39)
    · simp only [dif_pos hle] at h
      exact numberFinish_ne_exhausted _ _ _ _ h
    · simp only [dif_neg hle] at h; cases h

theorem numberAt_ne_exhausted (bs : Bytes) (start : Nat) :
    numberAt bs start ≠ .exhausted := by
  unfold numberAt
  split
  · split
    · intro h; cases h
    · intro h; exact numberFirst_ne_exhausted _ _ _ _ _ _ h
  · split
    · intro h; cases h
    · intro h; exact numberFirst_ne_exhausted _ _ _ _ _ _ h

/-! ## The arithmetic of the invariant -/

/-- A value at `i` with one more than twice the remaining bytes hands its tail a
budget of twice the remaining bytes at the first non-space index. -/
private theorem value_step_bound {L i first f : Nat} (hi : i < L)
    (hge : i + 1 ≤ first) (hh : 2 * (L - i) + 1 ≤ f + 1) :
    2 * (L - first) + 2 ≤ f := by
  omega

/-- A tail at `i` hands the value at the same cursor one unit, which the value
bound still covers. -/
private theorem tail_value_bound {L i f : Nat} (hg : 2 * (L - i) + 2 ≤ f + 1) :
    2 * (L - i) + 1 ≤ f := by
  omega

/-- A tail that consumed a value and a comma recurses at a cursor at least two
bytes on, which the tail bound still covers. -/
private theorem tail_rec_bound {L i j f : Nat} (hi : i < L) (hj : i + 2 ≤ j)
    (hg : 2 * (L - i) + 2 ≤ f + 1) : 2 * (L - j) + 2 ≤ f := by
  omega

/-- A member tail at `i` hands its value, at least two bytes on, one unit of
fuel, which the value bound still covers. -/
private theorem members_value_bound {L i vp f : Nat} (hi : i < L) (hv : i + 2 ≤ vp)
    (hg : 2 * (L - i) + 2 ≤ f + 1) : 2 * (L - vp) + 1 ≤ f := by
  omega

/-- A successful value starts inside the document. -/
private theorem parseValue_done_lt {bs : Bytes} {i d fuel : Nat} {p : Parsed i}
    (h : parseValue bs i d fuel = .done p) : i < bs.length := by
  cases hb : bs[i]? with
  | some b => exact (ByteString.getElem?_eq_some_iff.mp hb).1
  | none =>
      cases fuel with
      | zero =>
          rw [parseValue] at h
          cases h
      | succ f =>
          rw [parseValue, hb] at h
          cases h

/-- The value recursion's successor equation, so the value body is read without
the fuel match. -/
private theorem parseValue_succ (bs : Bytes) (i depth f : Nat) :
    parseValue bs i depth (Nat.succ f) =
      (match bs[i]? with
      | none => .bad ⟨.unexpectedByte, i⟩
      | some 0x7B =>
          if depth ≥ maxDepth then .depth i
          else
            match bs[skipFrom bs (i + 1)]? with
            | some 0x7D =>
                .done ⟨.object [], skipFrom bs (i + 1) + 1, by
                  unfold skipFrom
                  omega⟩
            | _ =>
                match parseMembersTail bs (skipFrom bs (i + 1)) (depth + 1) f with
                | .done t =>
                    .done ⟨.object t.members, t.next, by
                      have ht := t.moved
                      unfold skipFrom at ht
                      omega⟩
                | .bad r => .bad r
                | .depth o => .depth o
                | .exhausted => .exhausted
      | some 0x5B =>
          if depth ≥ maxDepth then .depth i
          else
            match bs[skipFrom bs (i + 1)]? with
            | some 0x5D =>
                .done ⟨.array [], skipFrom bs (i + 1) + 1, by
                  unfold skipFrom
                  omega⟩
            | _ =>
                match parseElemsTail bs (skipFrom bs (i + 1)) (depth + 1) f with
                | .done t =>
                    .done ⟨.array t.values, t.next, by
                      have ht := t.moved
                      unfold skipFrom at ht
                      omega⟩
                | .bad r => .bad r
                | .depth o => .depth o
                | .exhausted => .exhausted
      | some 0x22 => stringAt bs i
      | some 0x2D => numberAt bs i
      | some b =>
          if isDigit b then numberAt bs i
          else if (b = 0x74 ∨ b = 0x66 ∨ b = 0x6E) then literalAt bs i
          else .bad ⟨.unexpectedByte, i⟩) := by
  rw [parseValue.eq_def]
  rfl

/-! ## The mutual no-exhaustion induction -/

theorem no_exhaust (fuel : Nat) :
    ∀ (bs : Bytes) (i d : Nat),
      (2 * (bs.length - i) + 1 ≤ fuel → parseValue bs i d fuel ≠ .exhausted) ∧
      (2 * (bs.length - i) + 2 ≤ fuel → parseElemsTail bs i d fuel ≠ .exhausted) ∧
      (2 * (bs.length - i) + 2 ≤ fuel → parseMembersTail bs i d fuel ≠ .exhausted) := by
  induction fuel with
  | zero =>
      intro bs i d
      refine ⟨?_, ?_, ?_⟩ <;> (intro hh; exact False.elim (by omega))
  | succ f ih =>
      intro bs i d
      refine ⟨?_, ?_, ?_⟩
      · intro hv
        rw [parseValue_succ]
        by_cases hi : i < bs.length
        · have hbnd : 2 * (bs.length - skipFrom bs (i + 1)) + 2 ≤ f :=
            value_step_bound hi (skipFrom_ge bs (i + 1)) hv
          have hMNe := (ih bs (skipFrom bs (i + 1)) (d + 1)).2.2 hbnd
          have hENe := (ih bs (skipFrom bs (i + 1)) (d + 1)).2.1 hbnd
          split
          · intro h; cases h
          · split
            · intro h; cases h
            · split
              · intro h; cases h
              · cases hm : parseMembersTail bs (skipFrom bs (i + 1)) (d + 1) f with
                | done t => intro h; cases h
                | bad r => intro h; cases h
                | depth o => intro h; cases h
                | exhausted => intro h; exact hMNe hm
          · split
            · intro h; cases h
            · split
              · intro h; cases h
              · cases he : parseElemsTail bs (skipFrom bs (i + 1)) (d + 1) f with
                | done t => intro h; cases h
                | bad r => intro h; cases h
                | depth o => intro h; cases h
                | exhausted => intro h; exact hENe he
          · intro h; exact absurd h (stringAt_ne_exhausted bs i)
          · intro h; exact absurd h (numberAt_ne_exhausted bs i)
          · split
            · intro h; exact absurd h (numberAt_ne_exhausted bs i)
            · split
              · intro h; exact absurd h (literalAt_ne_exhausted bs i)
              · intro h; cases h
        · have hnone : bs[i]? = none := getElem?_eq_none_of_le (by omega)
          rw [hnone]
          intro h; cases h
      · intro hg
        simp only [parseElemsTail]
        cases hres : parseValue bs i d f with
        | done p =>
            dsimp only
            have hi : i < bs.length := parseValue_done_lt hres
            have hj : i + 2 ≤ skipFrom bs (skipFrom bs p.next + 1) := by
              have h1 := p.consumed
              have h2 := skipFrom_ge bs (skipFrom bs p.next + 1)
              have h3 := skipFrom_ge bs p.next
              omega
            have hbnd :
                2 * (bs.length - skipFrom bs (skipFrom bs p.next + 1)) + 2 ≤ f :=
              tail_rec_bound hi hj hg
            have hrecNe := (ih bs (skipFrom bs (skipFrom bs p.next + 1)) d).2.1 hbnd
            split
            · intro h; cases h
            · cases hrec : parseElemsTail bs (skipFrom bs (skipFrom bs p.next + 1)) d f with
              | done t => intro h; cases h
              | bad r => intro h; cases h
              | depth o => intro h; cases h
              | exhausted => intro h; exact hrecNe hrec
            · intro h; cases h
        | bad r => intro h; cases h
        | depth o => intro h; cases h
        | exhausted =>
            intro h
            exact absurd hres ((ih bs i d).1 (tail_value_bound hg))
      · intro hg
        simp only [parseMembersTail]
        by_cases hi : i < bs.length
        · split
          · cases hs : stringAt bs i with
            | done kp =>
                dsimp only
                generalize hv : kp.value = vv
                cases vv with
                | string cs =>
                    dsimp only
                    have hvpos : i + 2 ≤
                        skipFrom bs (skipFrom bs kp.next + 1) := by
                      have h1 := kp.consumed
                      have h2 := skipFrom_ge bs (skipFrom bs kp.next + 1)
                      have h3 := skipFrom_ge bs kp.next
                      omega
                    have hvbound : 2 * (bs.length -
                        skipFrom bs (skipFrom bs kp.next + 1)) + 1 ≤ f :=
                      members_value_bound hi hvpos hg
                    have hpvNe := (ih bs
                      (skipFrom bs (skipFrom bs kp.next + 1)) d).1 hvbound
                    split
                    · cases hp : parseValue bs
                        (skipFrom bs (skipFrom bs kp.next + 1)) d f with
                      | done v =>
                          dsimp only
                          have hj : i + 2 ≤
                              skipFrom bs (skipFrom bs v.next + 1) := by
                            have h1 := v.consumed
                            have h2 := skipFrom_ge bs (skipFrom bs v.next + 1)
                            have h3 := skipFrom_ge bs v.next
                            omega
                          have hrb : 2 * (bs.length -
                              skipFrom bs (skipFrom bs v.next + 1)) + 2 ≤ f :=
                            tail_rec_bound hi hj hg
                          have hrNe := (ih bs
                            (skipFrom bs (skipFrom bs v.next + 1))
                            d).2.2 hrb
                          split
                          · intro h; cases h
                          · cases hr : parseMembersTail bs
                              (skipFrom bs (skipFrom bs v.next + 1))
                              d f with
                            | done t => intro h; cases h
                            | bad r => intro h; cases h
                            | depth o => intro h; cases h
                            | exhausted => intro h; exact hrNe hr
                          · intro h; cases h
                      | bad r => intro h; cases h
                      | depth o => intro h; cases h
                      | exhausted => intro h; exact hpvNe hp
                    · intro h; cases h
                | null => intro h; cases h
                | bool bb => intro h; cases h
                | number lex => intro h; cases h
                | array es => intro h; cases h
                | object ms => intro h; cases h
            | bad r => intro h; cases h
            | depth o => intro h; cases h
            | exhausted => intro h; exact (stringAt_ne_exhausted bs i) hs
          · intro h; cases h
        · have hnone : bs[i]? = none := getElem?_eq_none_of_le (by omega)
          rw [hnone]
          intro h; cases h

/-! ## The document corollary -/

/-- The three functions never exhaust under their position budgets. -/
theorem fuel_no_exhaust (fuel : Nat) (bs : Bytes) (i d : Nat) :
    (2 * (bs.length - i) + 1 ≤ fuel → parseValue bs i d fuel ≠ .exhausted) ∧
    (2 * (bs.length - i) + 2 ≤ fuel → parseElemsTail bs i d fuel ≠ .exhausted) ∧
    (2 * (bs.length - i) + 2 ≤ fuel → parseMembersTail bs i d fuel ≠ .exhausted) :=
  no_exhaust fuel bs i d

/-- The value recursion never exhausts its fuel on a document-sized budget. -/
theorem parseValue_ne_exhausted (bs : Bytes) (i d fuel : Nat)
    (h : 2 * (bs.length - i) + 1 ≤ fuel) : parseValue bs i d fuel ≠ .exhausted :=
  (fuel_no_exhaust fuel bs i d).1 h

/-- The element tail never exhausts its fuel on a document-sized budget. -/
theorem parseElemsTail_ne_exhausted (bs : Bytes) (i d fuel : Nat)
    (h : 2 * (bs.length - i) + 2 ≤ fuel) : parseElemsTail bs i d fuel ≠ .exhausted :=
  (fuel_no_exhaust fuel bs i d).2.1 h

/-- The member tail never exhausts its fuel on a document-sized budget. -/
theorem parseMembersTail_ne_exhausted (bs : Bytes) (i d fuel : Nat)
    (h : 2 * (bs.length - i) + 2 ≤ fuel) : parseMembersTail bs i d fuel ≠ .exhausted :=
  (fuel_no_exhaust fuel bs i d).2.2 h

/-- The fused parser never reports `badTape`: the document budget always suffices. -/
theorem fusedParse_ne_badTape (bs : Bytes) : fusedParse bs ≠ .badTape := by
  intro h
  simp only [fusedParse, fusedParseWith] at h
  have hbnd : 2 * (bs.length - skipFrom bs 0) + 1 ≤ docFuel bs := by
    simp only [docFuel]
    have hle := skipFrom_le_length bs 0 (Nat.zero_le _)
    have hge := skipFrom_ge bs 0
    omega
  have hp := (no_exhaust (docFuel bs) bs (skipFrom bs 0) 0).1 hbnd
  cases hs : parseValue bs (skipFrom bs 0) 0 (docFuel bs) with
  | done p =>
      rw [hs] at h
      by_cases hlt : skipFrom bs p.next < bs.length
      · simp only [if_pos hlt] at h
        simp only [resolveRefusal] at h
        by_cases hutf : strictUtf8 bs = true
        · simp only [if_pos hutf] at h; cases h
        · simp only [if_neg hutf] at h; cases h
      · simp only [if_neg hlt] at h; cases h
  | bad r =>
      rw [hs] at h
      simp only [resolveRefusal] at h
      by_cases hutf : strictUtf8 bs = true
      · simp only [if_pos hutf] at h; cases h
      · simp only [if_neg hutf] at h; cases h
  | depth o =>
      rw [hs] at h
      simp only [resolveDepth] at h
      by_cases hutf : strictUtf8 bs = true
      · simp only [if_pos hutf] at h; cases h
      · simp only [if_neg hutf] at h; cases h
  | exhausted => exact False.elim (absurd hs hp)

/-- The L1-24 budget-adequacy statement. -/
theorem fuel_adequate_holds : fuel_adequate :=
  fusedParse_ne_badTape

/-! ## Concrete witnesses -/

theorem w_empty : fusedParse (ByteString.literal []) ≠ .badTape :=
  fusedParse_ne_badTape _

theorem w_nested3 :
    fusedParse (ByteString.literal [0x5B, 0x5B, 0x5B, 0x5D, 0x5D, 0x5D]) ≠ .badTape :=
  fusedParse_ne_badTape _

theorem w_numbers :
    fusedParse (ByteString.literal [0x5B, 0x31, 0x2C, 0x32, 0x2C, 0x33, 0x5D]) ≠ .badTape :=
  fusedParse_ne_badTape _

theorem w_object :
    fusedParse (ByteString.literal
      [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x5B, 0x31, 0x5D, 0x7D]) ≠ .badTape :=
  fusedParse_ne_badTape _

theorem w_unterminated :
    fusedParse (ByteString.literal [0x5B, 0x5B, 0x5B]) ≠ .badTape :=
  fusedParse_ne_badTape _

theorem w_nestedDoc :
    fusedParse (nestedDoc 1023) ≠ .badTape :=
  fusedParse_ne_badTape _

#print axioms fuel_adequate_holds
#print axioms fusedParse_ne_badTape
#print axioms parseValue_ne_exhausted
#print axioms parseElemsTail_ne_exhausted
#print axioms parseMembersTail_ne_exhausted

end Zjson.ParserProof.ModelFused
