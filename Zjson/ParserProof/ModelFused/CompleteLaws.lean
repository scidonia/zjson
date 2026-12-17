/-
# Completeness of the fused value recursion

The value recursion's completeness: every value the strict grammar derives at an
index is what `parseValue` returns, at the grammar's end, provided the fuel
dominates the remaining input.  The element and member tails have the matching
statements.  The literal, number and string leaves are taken as hypotheses
(`LeavesComplete`); this module proves the recursion conditional on them.

The fuel measure is `2 * (length - i) + 1` for the tails and `2 * (length - i)`
for the value at `i`: the value branch hands its tail `f`, the tail hands its
value `f`, and the tail hands its own recursion `f` after a value and separator,
each of which consumes at least one byte.  The document corollary instantiates
the measure at `docFuel`.
-/
import Zjson.ParserProof.ModelFused.Fused
import Zjson.ParserProof.ModelFused.LeafContracts
import Zjson.ParserProof.ModelFused.Utf8Bridge

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Byte and run helpers -/

/-- An index that a successful lookup found is inside the input. -/
private theorem length_gt_of_get? {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) : i < bs.length := by
  have h' : bs.toList[i]? = some b := by
    rw [ByteString.toList_getElem?_eq_getElem?]
    exact h
  have := (List.getElem?_eq_some_iff.mp h').1
  rw [ByteString.length_eq_size, ← ByteString.toList_length]
  exact this

/-- An index at or past the end has no byte. -/
private theorem getElem?_eq_none_of_le {bs : Bytes} {i : Nat} (h : bs.length ≤ i) :
    bs[i]? = none := by
  rw [ByteString.getElem?_eq_data]
  exact Array.getElem?_eq_none (by simpa [ByteArray.size_data] using h)

/-- A whitespace run that stops at `n` is `n`. -/
private theorem spaceRun_eq_of_all {l : Bytes} {n : Nat} {b : UInt8}
    (hall : ∀ k c, k < n → l[k]? = some c → IsSpaceB c = true)
    (hn : l[n]? = some b) (hns : IsSpaceB b = false) :
    spaceRun l = n := by
  induction l using ByteString.induction_on generalizing n with
  | h0 => simp [ByteString.getElem?_empty] at hn
  | hs a t ih =>
      cases n with
      | zero =>
          have ha : IsSpaceB a = false := by
            have h0 : (a +: t)[0]? = some b := hn
            simp only [ByteString.getElem?_cons_zero] at h0
            injection h0 with h0
            rw [h0]; exact hns
          rw [spaceRun_cons]
          simp [ha]
      | succ m =>
          have ha : IsSpaceB a = true := hall 0 a (by omega) rfl
          have htail : ∀ k c, k < m → t[k]? = some c → IsSpaceB c = true := by
            intro k c hk hc
            exact hall (k+1) c (by omega)
              (by simpa only [ByteString.getElem?_cons_succ] using hc)
          have hnt : t[m]? = some b := by
            simpa only [ByteString.getElem?_cons_succ] using hn
          have ih' : spaceRun t = m := ih htail hnt
          rw [spaceRun_cons]
          simp only [ha, if_true]
          omega

/-- A whitespace run ending at a non-whitespace byte ends exactly at that byte:
the `skipFrom` equality the tails use to see the delimiter at the cursor. -/
private theorem skipFrom_eq_of_spaceAt {bs : Bytes} {i j : Nat} {b : UInt8}
    (hsp : SpaceAt bs i j) (hj : bs[j]? = some b) (hns : IsSpaceB b = false) :
    skipFrom bs i = j := by
  obtain ⟨hij, hall⟩ := hsp
  have hspace : ∀ k c, k < j - i → (bs.drop i)[k]? = some c → IsSpaceB c = true := by
    intro k c hk hc
    rw [ByteString.getElem?_drop] at hc
    exact hall (i + k) c (by omega) (by omega) hc
  have hni : (bs.drop i)[j - i]? = some b := by
    rw [ByteString.getElem?_drop, Nat.add_sub_of_le hij]
    exact hj
  have h := spaceRun_eq_of_all hspace hni hns
  rw [skipFrom_def]
  rw [h]
  omega

/-! ## Value starts -/

/-- The bytes a value can start with. -/
private def ValueStartB (b : UInt8) : Bool :=
  decide (b = 0x6E) || decide (b = 0x74) || decide (b = 0x66) ||
  decide (b = 0x22) || decide (b = 0x5B) || decide (b = 0x7B) ||
  decide (b = 0x2D) || IsDigitB b

private theorem isDigit_not_space {b : UInt8} (h : IsDigitB b = true) :
    IsSpaceB b = false := by
  simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [UInt8.le_iff_toNat_le] at h1 h2
  have h20 : decide (b = 0x20) = false := by
    rw [decide_eq_false_iff_not]; intro hb; subst hb; simp at h1
  have h09 : decide (b = 0x09) = false := by
    rw [decide_eq_false_iff_not]; intro hb; subst hb; simp at h1
  have h0a : decide (b = 0x0A) = false := by
    rw [decide_eq_false_iff_not]; intro hb; subst hb; simp at h1
  have h0d : decide (b = 0x0D) = false := by
    rw [decide_eq_false_iff_not]; intro hb; subst hb; simp at h1
  simp only [IsSpaceB, h20, h09, h0a, h0d, Bool.or_false]

private theorem valueStart_not_space {b : UInt8} (h : ValueStartB b = true) :
    IsSpaceB b = false := by
  simp only [ValueStartB] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · exact isDigit_not_space h

private theorem valueStart_closeBracket : ValueStartB 0x5D = false := by decide

/-- The first number digit of a `1*DIGIT`. -/
private theorem intPart_head {b : UInt8} {rest : Bytes}
    (h : IntPart (b +: rest)) : IsDigitB b = true := by
  have key : ∀ {bs : Bytes}, IntPart bs → ∀ b rest, bs = b +: rest → IsDigitB b = true := by
    intro bs hbs
    cases hbs with
    | zero =>
        intro b rest heq
        rw [ByteString.cons_inj] at heq
        rw [← heq.1]; decide
    | lead h1 h2 _ =>
        intro b rest heq
        rw [ByteString.cons_inj] at heq
        rw [← heq.1]
        simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨UInt8.le_trans (by decide : (0x30 : UInt8) ≤ 0x31) h1, h2⟩
  exact key h b rest rfl

/-- The first digit of a number body. -/
private theorem numBody_head {bs : Bytes} (h : NumBody bs) :
    ∀ b rest, bs = b +: rest → IsDigitB b = true := by
  cases h with
  | plain hi =>
      intro b rest heq
      exact intPart_head (by rwa [heq] at hi)
  | frac hi hf =>
      intro b rest heq
      cases hi with
      | zero =>
          simp only [ByteString.cons_append, ByteString.cons_inj] at heq
          rw [← heq.1]; decide
      | lead h1 h2 hr =>
          simp only [ByteString.cons_append, ByteString.cons_inj] at heq
          rw [← heq.1]
          exact intPart_head (.lead h1 h2 hr)
  | exp hi he =>
      intro b rest heq
      cases hi with
      | zero =>
          simp only [ByteString.cons_append, ByteString.cons_inj] at heq
          rw [← heq.1]; decide
      | lead h1 h2 hr =>
          simp only [ByteString.cons_append, ByteString.cons_inj] at heq
          rw [← heq.1]
          exact intPart_head (.lead h1 h2 hr)
  | fracExp hi hf he =>
      intro b rest heq
      cases hi with
      | zero =>
          simp only [ByteString.cons_append, ByteString.cons_inj] at heq
          rw [← heq.1]; decide
      | lead h1 h2 hr =>
          simp only [ByteString.cons_append, ByteString.cons_inj] at heq
          rw [← heq.1]
          exact intPart_head (.lead h1 h2 hr)

/-- A number's first byte is a minus or a digit. -/
private theorem rfcNumber_head {lex : Bytes} (h : RfcNumber lex) :
    ∀ b rest, lex = b +: rest → IsDigitB b = true ∨ b = 0x2D := by
  cases h with
  | pos hb =>
      intro b rest heq
      exact Or.inl (numBody_head hb b rest heq)
  | neg hb =>
      intro b rest heq
      simp only [ByteString.cons_inj] at heq
      exact Or.inr (heq.1.symm)

/-- The start byte of a value, and that it is a value start. -/
private theorem valueAt_startB {m : Strictness} {bs : Bytes} {i : Nat} {v : Value}
    {j : Nat} (h : ValueAt m bs i v j) :
    ∃ b, bs[i]? = some b ∧ ValueStartB b = true := by
  cases h with
  | null hp => exact ⟨0x6E, hasPrefix_head_lit hp, by decide⟩
  | true hp => exact ⟨0x74, hasPrefix_head_lit hp, by decide⟩
  | false hp => exact ⟨0x66, hasPrefix_head_lit hp, by decide⟩
  | string hs => exact ⟨0x22, hs.1, by decide⟩
  | array hl _ _ => exact ⟨0x5B, hl, by decide⟩
  | object hl _ _ => exact ⟨0x7B, hl, by decide⟩
  | number hn =>
      obtain ⟨hij, hnum⟩ := hn
      have hne := rfcNumber_nonempty hnum
      have hlen : ((bs.drop i).take (j - i)).length = min (j - i) (bs.length - i) := by
        rw [ByteString.length_take, ByteString.length_drop]
      have hmpos : 0 < min (j - i) (bs.length - i) := by rwa [hlen] at hne
      have hpos : 0 < j - i := by omega
      have hlt : i < bs.length := by omega
      obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
      have hdrop := ByteString.drop_eq_getElem_cons (ByteString.getElem?_eq_getElem hlt)
      have hlex : (bs.drop i).take (j - i) = bs[i] +: ((bs.drop (i + 1)).take m) := by
        rw [hm, hdrop, ByteString.take_succ_cons]
      have hnum' : RfcNumber (bs[i] +: (bs.drop (i + 1)).take m) := by
        rwa [hlex] at hnum
      have hhead : IsDigitB bs[i] = true ∨ bs[i] = 0x2D := rfcNumber_head hnum' _ _ rfl
      refine ⟨bs[i], ByteString.getElem?_eq_getElem hlt, ?_⟩
      rcases hhead with h | h
      · simp [ValueStartB, h]
      · simp [ValueStartB, h]

/-! ## Grammar inversion heads -/

private theorem elems_first_valueAt {m : Strictness} {bs : Bytes} {i : Nat}
    {vs : List Value} {k : Nat} (h : Elems m bs i vs k) :
    ∃ v j, ValueAt m bs i v j := by
  cases h with
  | last hv _ => exact ⟨_, _, hv⟩
  | cons hv _ _ _ _ => exact ⟨_, _, hv⟩

private theorem members_first_stringAt {m : Strictness} {bs : Bytes} {i : Nat}
    {ms : List (List Nat × Value)} {k : Nat} (h : Members m bs i ms k) :
    ∃ (cs : List Nat) (j : Nat), StringAt m bs i j cs := by
  cases h with
  | last hm _ =>
      cases hm with
      | mk hk _ _ _ _ => exact ⟨_, _, hk⟩
  | cons hm _ _ _ _ =>
      cases hm with
      | mk hk _ _ _ _ => exact ⟨_, _, hk⟩

/-- An element of a list is no deeper than the list. -/
private theorem value_depth_le_elemsDepth :
    ∀ (vs : List Value) {v : Value}, v ∈ vs → v.depth ≤ elemsDepth vs
  | [], v, hv => by simp at hv
  | e :: es, v, hv => by
      rw [elemsDepth]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (value_depth_le_elemsDepth es hv') (Nat.le_max_right _ _)

/-- A member's value is no deeper than the member list. -/
private theorem value_depth_le_membersDepth :
    ∀ (ms : List (List Nat × Value)) {v : Value}, (∃ k, (k, v) ∈ ms) →
      v.depth ≤ membersDepth ms
  | [], v, hv => by simp at hv
  | m :: ms, v, hv => by
      rw [membersDepth]
      rcases hv with ⟨k, hk⟩
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (value_depth_le_membersDepth ms ⟨k, hk'⟩) (Nat.le_max_right _ _)

/-! ## Follow bytes -/

private theorem isSpace_runEnd {b : UInt8} (h : IsSpaceB b = true) :
    isRunEnd b = true := by
  simp only [IsSpaceB, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

/-- A value followed by whitespace and then a run-end byte ends at a run end. -/
private theorem runEndAt_of_spaceAt {bs : Bytes} {j k : Nat} {c : UInt8}
    (hsp : SpaceAt bs j k) (hk : bs[k]? = some c) (hr : isRunEnd c = true) :
    RunEndAt bs j := by
  rcases Nat.lt_or_ge j k with hlt | hge
  · have hklt : k < bs.length := length_gt_of_get? hk
    have hb : ∃ b, bs[j]? = some b := by
      cases hbj : bs[j]? with
      | none =>
          exfalso
          have hge' := ge_of_getElem?_eq_none hbj
          have hlen : bs.length = bs.size := ByteString.length_eq_size bs
          omega
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hb
    exact Or.inr ⟨b, hb, isSpace_runEnd (hsp.2 j b (Nat.le_refl _) hlt hb)⟩
  · have hjk : j = k := by have := hsp.1; omega
    subst hjk
    exact Or.inr ⟨c, hk, hr⟩

/-- At the document's end, no byte follows: the top-level value's run end. -/
private theorem runEndAt_of_skipFrom_length {bs : Bytes} {j : Nat}
    (h : skipFrom bs j = bs.length) : RunEndAt bs j := by
  rcases Nat.lt_or_ge j bs.length with hlt | hge
  · have hb : ∃ b, bs[j]? = some b := by
      cases hbj : bs[j]? with
      | none =>
          exfalso
          have hge' := ge_of_getElem?_eq_none hbj
          have hlen : bs.length = bs.size := ByteString.length_eq_size bs
          omega
      | some b => exact ⟨b, rfl⟩
    obtain ⟨b, hb⟩ := hb
    have hpos : 0 < spaceRun (bs.drop j) := by
      rw [skipFrom_def] at h; omega
    rw [ByteString.drop_eq_getElem_cons hb, spaceRun_cons] at hpos
    by_cases hs : IsSpaceB b = true
    · exact Or.inr ⟨b, hb, isSpace_runEnd hs⟩
    · simp [hs] at hpos
  · exact Or.inl (getElem?_eq_none_of_le hge)

/-- The head of a grammar number: its first byte is a minus or a digit. -/
private theorem numberAt_head {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) :
    ∃ b, bs[i]? = some b ∧ (b = 0x2D ∨ IsDigitB b = true) := by
  obtain ⟨hij, hnum⟩ := h
  have hne := rfcNumber_nonempty hnum
  have hlen : ((bs.drop i).take (j - i)).length = min (j - i) (bs.length - i) := by
    rw [ByteString.length_take, ByteString.length_drop]
  have hmpos : 0 < min (j - i) (bs.length - i) := by rwa [hlen] at hne
  have hpos : 0 < j - i := by omega
  have hlt : i < bs.length := by omega
  obtain ⟨m, hm⟩ : ∃ m, j - i = m + 1 := ⟨j - i - 1, by omega⟩
  have hdrop := ByteString.drop_eq_getElem_cons (ByteString.getElem?_eq_getElem hlt)
  have hlex : (bs.drop i).take (j - i) = bs[i] +: ((bs.drop (i + 1)).take m) := by
    rw [hm, hdrop, ByteString.take_succ_cons]
  have hnum' : RfcNumber (bs[i] +: (bs.drop (i + 1)).take m) := by
    rwa [hlex] at hnum
  exact ⟨bs[i], ByteString.getElem?_eq_getElem hlt, Or.symm (rfcNumber_head hnum' _ _ rfl)⟩

/-! ## Grammar inversion for the container branches -/

private theorem valueAt_array_inv {m : Strictness} {bs : Bytes} {i : Nat} {v : Value}
    {j : Nat} (h : ValueAt m bs i v j) (hb : bs[i]? = some 0x5B) :
    ∃ vs k, v = .array vs ∧ ArrBody m bs (skipFrom bs (i + 1)) vs k ∧
      bs[k]? = some 0x5D ∧ j = k + 1 := by
  cases h with
  | null hp =>
      have hh := hasPrefix_head_lit hp
      rw [hb] at hh
      exact absurd (Option.some.inj hh) (by decide)
  | true hp =>
      have hh := hasPrefix_head_lit hp
      rw [hb] at hh
      exact absurd (Option.some.inj hh) (by decide)
  | false hp =>
      have hh := hasPrefix_head_lit hp
      rw [hb] at hh
      exact absurd (Option.some.inj hh) (by decide)
  | number hn =>
      obtain ⟨b, hb', hhead⟩ := numberAt_head hn
      rw [hb] at hb'
      have hbeq : b = 0x5B := (Option.some.inj hb').symm
      subst hbeq
      rcases hhead with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  | string hs =>
      have hq := hs.1
      rw [hb] at hq
      exact absurd (Option.some.inj hq) (by decide)
  | array _ hbody hr => exact ⟨_, _, rfl, hbody, hr, rfl⟩
  | object hl _ _ =>
      rw [hb] at hl
      exact absurd (Option.some.inj hl) (by decide)

private theorem valueAt_object_inv {m : Strictness} {bs : Bytes} {i : Nat} {v : Value}
    {j : Nat} (h : ValueAt m bs i v j) (hb : bs[i]? = some 0x7B) :
    ∃ ms k, v = .object ms ∧ ObjBody m bs (skipFrom bs (i + 1)) ms k ∧
      bs[k]? = some 0x7D ∧ j = k + 1 := by
  cases h with
  | null hp =>
      have hh := hasPrefix_head_lit hp
      rw [hb] at hh
      exact absurd (Option.some.inj hh) (by decide)
  | true hp =>
      have hh := hasPrefix_head_lit hp
      rw [hb] at hh
      exact absurd (Option.some.inj hh) (by decide)
  | false hp =>
      have hh := hasPrefix_head_lit hp
      rw [hb] at hh
      exact absurd (Option.some.inj hh) (by decide)
  | number hn =>
      obtain ⟨b, hb', hhead⟩ := numberAt_head hn
      rw [hb] at hb'
      have hbeq : b = 0x7B := (Option.some.inj hb').symm
      subst hbeq
      rcases hhead with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  | string hs =>
      have hq := hs.1
      rw [hb] at hq
      exact absurd (Option.some.inj hq) (by decide)
  | array hl _ _ =>
      rw [hb] at hl
      exact absurd (Option.some.inj hl) (by decide)
  | object _ hbody hr => exact ⟨_, _, rfl, hbody, hr, rfl⟩

/-- A value starts where the whitespace run before it ends. -/
private theorem skipFrom_of_spaceAt_value {bs : Bytes} {j k : Nat} {v : Value} {j' : Nat}
    (h : SpaceAt bs j k) (hv : ValueAt .strict bs k v j') : skipFrom bs j = k := by
  obtain ⟨b, hb, hstart⟩ := valueAt_startB hv
  exact skipFrom_eq_of_spaceAt h hb (valueStart_not_space hstart)

/-- A string starts where the whitespace run before it ends. -/
private theorem skipFrom_of_spaceAt_string {bs : Bytes} {j k : Nat} {cs : List Nat}
    {j' : Nat} (h : SpaceAt bs j k) (hk : StringAt .strict bs k j' cs) :
    skipFrom bs j = k :=
  skipFrom_eq_of_spaceAt h hk.1 (by decide)

/-- A string's end is at or after its start. -/
private theorem stringAt_le {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : i ≤ j := by
  obtain ⟨h0, rest, hstr, hdrop⟩ := h
  have hlt := strChars_suffix_lt hstr
  rw [← hdrop, ByteString.length_drop, ByteString.length_drop] at hlt
  have hi : i < bs.length := length_gt_of_get? h0
  omega

/-- The first element of an element list, at the parser's own resumption index. -/
private theorem elems_head {bs : Bytes} {i k : Nat} {vs : List Value}
    (h : Elems .strict bs i vs k) :
    ∃ (v : Value) (j1 j2 : Nat) (rest : List Value),
      vs = v :: rest ∧ ValueAt .strict bs i v j1 ∧ SpaceAt bs j1 j2 ∧
      ((rest = [] ∧ j2 = k) ∨
        (bs[j2]? = some 0x2C ∧ Elems .strict bs (skipFrom bs (j2 + 1)) rest k)) := by
  cases h with
  | last hv hw =>
      exact ⟨_, _, _, [], rfl, hv, hw, Or.inl ⟨rfl, rfl⟩⟩
  | cons hv hw1 hc hw2 hr =>
      refine ⟨_, _, _, _, rfl, hv, hw1, Or.inr ⟨hc, ?_⟩⟩
      obtain ⟨v3, j3, hv3⟩ := elems_first_valueAt hr
      rw [skipFrom_of_spaceAt_value hw2 hv3]
      exact hr

/-- The first member of a member list, at the parser's own resumption indices. -/
private theorem members_head {bs : Bytes} {i k : Nat} {ms : List (List Nat × Value)}
    (h : Members .strict bs i ms k) :
    ∃ (nm : List Nat) (v : Value) (j1 jc j3 j4 j5 : Nat)
      (rest : List (List Nat × Value)),
      ms = (nm, v) :: rest ∧ StringAt .strict bs i j1 nm ∧
      SpaceAt bs j1 jc ∧ bs[jc]? = some 0x3A ∧ SpaceAt bs (jc + 1) j3 ∧
      ValueAt .strict bs j3 v j4 ∧ SpaceAt bs j4 j5 ∧
      ((rest = [] ∧ j5 = k) ∨
        (bs[j5]? = some 0x2C ∧ Members .strict bs (skipFrom bs (j5 + 1)) rest k)) := by
  cases h with
  | last hm hw =>
      cases hm with
      | mk hkStr hw1 hcol hw2 hv =>
          exact ⟨_, _, _, _, _, _, _, [], rfl, hkStr, hw1, hcol, hw2, hv, hw,
            Or.inl ⟨rfl, rfl⟩⟩
  | cons hm hw1 hc hw2 hr =>
      cases hm with
      | mk hkStr hw1' hcol hw2' hv =>
          refine ⟨_, _, _, _, _, _, _, _, rfl, hkStr, hw1', hcol, hw2', hv, hw1,
            Or.inr ⟨hc, ?_⟩⟩
          obtain ⟨cs3, j3', hs3⟩ := members_first_stringAt hr
          rw [skipFrom_of_spaceAt_string hw2 hs3]
          exact hr

/-- Ends are at or after starts, by strong induction on the remaining input.  The
measure is the byte count left: a container body starts strictly past its
opening bracket, a member's value strictly past its key.  The element list's own
value is at the same index, so its value analysis is inlined rather than stated
as another recursive projection. -/
private theorem grammar_le (bs : Bytes) :
    ∀ n i, bs.length - i ≤ n →
      (∀ (v : Value) (j : Nat), ValueAt .strict bs i v j → i ≤ j) ∧
      (∀ (vs : List Value) (k : Nat), Elems .strict bs i vs k → i ≤ k) ∧
      (∀ (ms : List (List Nat × Value)) (k : Nat), Members .strict bs i ms k → i ≤ k) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    have ihv : ∀ (i' : Nat), i < i' → i < bs.length →
        ∀ (v : Value) (j : Nat), ValueAt .strict bs i' v j → i' ≤ j := by
      intro i' hlt hiL v j hv
      have hbnd : bs.length - i' < n := by omega
      exact (ih (bs.length - i') hbnd i' (Nat.le_refl _)).1 v j hv
    have ihe : ∀ (i' : Nat), i < i' → i < bs.length →
        ∀ (vs : List Value) (k : Nat), Elems .strict bs i' vs k → i' ≤ k := by
      intro i' hlt hiL vs k he
      have hbnd : bs.length - i' < n := by omega
      exact (ih (bs.length - i') hbnd i' (Nat.le_refl _)).2.1 vs k he
    have ihm : ∀ (i' : Nat), i < i' → i < bs.length →
        ∀ (ms : List (List Nat × Value)) (k : Nat), Members .strict bs i' ms k → i' ≤ k := by
      intro i' hlt hiL ms k hm
      have hbnd : bs.length - i' < n := by omega
      exact (ih (bs.length - i') hbnd i' (Nat.le_refl _)).2.2 ms k hm
    have valueLeHere : ∀ (v : Value) (j : Nat), ValueAt .strict bs i v j → i ≤ j := by
      intro v j hv
      cases hv with
      | null _ => omega
      | true _ => omega
      | false _ => omega
      | number hn => exact hn.1
      | string hs => exact stringAt_le hs
      | array hl hb hr =>
          have hiL : i < bs.length := length_gt_of_get? hl
          cases hb with
          | empty _ =>
              have hge := skipFrom_ge bs (i + 1)
              omega
          | elems he hk =>
              have hlt : i < skipFrom bs (i + 1) := by
                have := skipFrom_ge bs (i + 1); omega
              have := ihe (skipFrom bs (i + 1)) hlt hiL _ _ he
              omega
      | object hl hb hr =>
          have hiL : i < bs.length := length_gt_of_get? hl
          cases hb with
          | empty _ =>
              have hge := skipFrom_ge bs (i + 1)
              omega
          | members hm hk =>
              have hlt : i < skipFrom bs (i + 1) := by
                have := skipFrom_ge bs (i + 1); omega
              have := ihm (skipFrom bs (i + 1)) hlt hiL _ _ hm
              omega
    refine ⟨valueLeHere, ?_, ?_⟩
    · intro vs k he
      obtain ⟨v, j1, j2, rest, rfl, hv, hsp, hcont⟩ := elems_head he
      have h1 := valueLeHere v j1 hv
      have hiL : i < bs.length := valueAt_lt_length hv
      have h2 := hsp.1
      rcases hcont with ⟨-, hj2k⟩ | ⟨hcomma, hrest⟩
      · omega
      · have hlt : i < skipFrom bs (j2 + 1) := by
          have := skipFrom_ge bs (j2 + 1); omega
        have h3 := ihe (skipFrom bs (j2 + 1)) hlt hiL rest k hrest
        omega
    · intro ms k hm
      obtain ⟨nm, v, j1, jc, j3, j4, j5, rest, rfl, hkStr, hsp1, hcol, hsp2, hv,
        hsp3, hcont⟩ := members_head hm
      have hiL : i < bs.length := length_gt_of_get? hkStr.1
      have h1 := stringAt_le hkStr
      have h2 := hsp1.1
      have h3 := hsp2.1
      have hlt3 : i < j3 := by omega
      have h4 := ihv j3 hlt3 hiL v j4 hv
      have h5 := hsp3.1
      rcases hcont with ⟨-, hj5k⟩ | ⟨hcomma, hrest⟩
      · omega
      · have hlt : i < skipFrom bs (j5 + 1) := by
          have := skipFrom_ge bs (j5 + 1); omega
        have h6 := ihm (skipFrom bs (j5 + 1)) hlt hiL rest k hrest
        omega

/-- A value's end is at or after its start. -/
private theorem valueAt_le_end {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (h : ValueAt .strict bs i v j) : i ≤ j :=
  (grammar_le bs (bs.length - i) i (Nat.le_refl _)).1 v j h

/-! ## The recursion's equation lemmas -/

private theorem parseValue_zero (bs : Bytes) (i depth : Nat) :
    parseValue bs i depth 0 = .exhausted := by
  rw [parseValue.eq_def]

private theorem parseValue_succ (bs : Bytes) (i depth f : Nat) :
    parseValue bs i depth (f + 1) =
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

private theorem parseElemsTail_zero (bs : Bytes) (i depth : Nat) :
    parseElemsTail bs i depth 0 = .exhausted := by
  rw [parseElemsTail.eq_def]

private theorem parseElemsTail_succ (bs : Bytes) (i depth f : Nat) :
    parseElemsTail bs i depth (f + 1) =
      (match parseValue bs i depth f with
      | .done p =>
          match bs[skipFrom bs p.next]? with
          | some 0x5D =>
              .done ⟨[p.value], skipFrom bs p.next + 1, by
                have hp := p.consumed
                unfold skipFrom
                omega⟩
          | some 0x2C =>
              match parseElemsTail bs (skipFrom bs (skipFrom bs p.next + 1))
                  depth f with
              | .done t =>
                  .done ⟨p.value :: t.values, t.next, by
                    have hp := p.consumed
                    have ht := t.moved
                    unfold skipFrom at ht
                    omega⟩
              | .bad r => .bad r
              | .depth o => .depth o
              | .exhausted => .exhausted
          | _ => .bad ⟨.expectedComma, skipFrom bs p.next⟩
      | .bad r => .bad r
      | .depth o => .depth o
      | .exhausted => .exhausted) := by
  rw [parseElemsTail.eq_def]
  rfl

private theorem parseMembersTail_zero (bs : Bytes) (i depth : Nat) :
    parseMembersTail bs i depth 0 = .exhausted := by
  rw [parseMembersTail.eq_def]

private theorem parseMembersTail_succ (bs : Bytes) (i depth f : Nat) :
    parseMembersTail bs i depth (f + 1) =
      (match bs[i]? with
      | some 0x22 =>
          match stringAt bs i with
          | .done kp =>
              match kp.value with
              | .string cs =>
                  match bs[skipFrom bs kp.next]? with
                  | some 0x3A =>
                      match parseValue bs (skipFrom bs (skipFrom bs kp.next + 1))
                          depth f with
                      | .done v =>
                          match bs[skipFrom bs v.next]? with
                          | some 0x7D =>
                              .done ⟨[(cs, v.value)], skipFrom bs v.next + 1, by
                                have hk := kp.consumed
                                have hv := v.consumed
                                unfold skipFrom at hv
                                unfold skipFrom
                                omega⟩
                          | some 0x2C =>
                              match parseMembersTail bs
                                  (skipFrom bs (skipFrom bs v.next + 1))
                                  depth f with
                              | .done t =>
                                  .done ⟨(cs, v.value) :: t.members, t.next, by
                                    have hk := kp.consumed
                                    have hv := v.consumed
                                    have ht := t.moved
                                    unfold skipFrom at hv ht
                                    omega⟩
                              | .bad r => .bad r
                              | .depth o => .depth o
                              | .exhausted => .exhausted
                          | _ => .bad ⟨.expectedComma, skipFrom bs v.next⟩
                      | .bad r => .bad r
                      | .depth o => .depth o
                      | .exhausted => .exhausted
                  | _ => .bad ⟨.expectedColon, skipFrom bs kp.next⟩
              | _ => .bad ⟨.unexpectedByte, i⟩
          | .bad r => .bad r
          | .depth o => .depth o
          | .exhausted => .exhausted
      | _ => .bad ⟨.unexpectedByte, i⟩) := by
  rw [parseMembersTail.eq_def]
  rfl

/-- The number branch at a digit start byte. -/
private theorem parseValue_succ_digit (bs : Bytes) (i depth f : Nat) (b : UInt8)
    (hb : bs[i]? = some b) (hd : isDigit b = true) :
    parseValue bs i depth (f + 1) = numberAt bs i := by
  rw [parseValue.eq_def]
  rw [hb]
  simp only [hd, ite_true]
  have h7 : b ≠ 0x7B := by intro h; subst h; simp [isDigit] at hd
  have h5 : b ≠ 0x5B := by intro h; subst h; simp [isDigit] at hd
  have h2 : b ≠ 0x22 := by intro h; subst h; simp [isDigit] at hd
  have hm : b ≠ 0x2D := by intro h; subst h; simp [isDigit] at hd
  simp only [h7, h5, h2, hm]
  simp only [hd, ite_true]

/-- The number branch at a minus sign. -/
private theorem parseValue_succ_minus (bs : Bytes) (i depth f : Nat)
    (hb : bs[i]? = some 0x2D) :
    parseValue bs i depth (f + 1) = numberAt bs i := by
  rw [parseValue.eq_def]
  rw [hb]
  rfl

/-- Two parsed values with the same value and cursor are equal. -/
private theorem parsed_ext {src : Nat} {a b : Parsed src}
    (hv : a.value = b.value) (hn : a.next = b.next) : a = b := by
  rcases a with ⟨va, na, pa⟩
  rcases b with ⟨vb, nb, pb⟩
  simp only at hv hn
  subst hv
  subst hn
  exact congrArg (fun p => (⟨va, na, p⟩ : Parsed src)) (Subsingleton.elim pa pb)

/-- Two element tails with the same values and cursor are equal. -/
private theorem elemsTail_ext {src : Nat} {a b : ElemsTail src}
    (hv : a.values = b.values) (hn : a.next = b.next) : a = b := by
  rcases a with ⟨va, na, pa⟩
  rcases b with ⟨vb, nb, pb⟩
  simp only at hv hn
  subst hv
  subst hn
  exact congrArg (fun p => (⟨va, na, p⟩ : ElemsTail src)) (Subsingleton.elim pa pb)

/-- Two member tails with the same members and cursor are equal. -/
private theorem membersTail_ext {src : Nat} {a b : MembersTail src}
    (hv : a.members = b.members) (hn : a.next = b.next) : a = b := by
  rcases a with ⟨va, na, pa⟩
  rcases b with ⟨vb, nb, pb⟩
  simp only at hv hn
  subst hv
  subst hn
  exact congrArg (fun p => (⟨va, na, p⟩ : MembersTail src)) (Subsingleton.elim pa pb)

/-! ## The three completeness predicates -/

private def ValueCompleteAt (bs : Bytes) (fuel : Nat) : Prop :=
  ∀ (i depth : Nat), 2 * (bs.length - i) ≤ fuel →
    ∀ (v : Value) (j : Nat), ValueAt .strict bs i v j → j ≤ bs.length →
      depth + Value.depth v ≤ maxDepth → RunEndAt bs j →
        ∃ p : Parsed i,
          parseValue bs i depth fuel = .done p ∧ p.value = v ∧ p.next = j

private def ElemsCompleteAt (bs : Bytes) (fuel : Nat) : Prop :=
  ∀ (i childDepth : Nat), 2 * (bs.length - i) + 1 ≤ fuel →
    ∀ (vs : List Value) (k : Nat), Elems .strict bs i vs k → k ≤ bs.length →
      bs[k]? = some 0x5D →
      (∀ v ∈ vs, childDepth + Value.depth v ≤ maxDepth) →
        ∃ t : ElemsTail i,
          parseElemsTail bs i childDepth fuel = .done t ∧ t.values = vs ∧
            t.next = k + 1

private def MembersCompleteAt (bs : Bytes) (fuel : Nat) : Prop :=
  ∀ (i childDepth : Nat), 2 * (bs.length - i) + 1 ≤ fuel →
    ∀ (ms : List (List Nat × Value)) (k : Nat), Members .strict bs i ms k →
      k ≤ bs.length → bs[k]? = some 0x7D →
      (∀ m ∈ ms, childDepth + Value.depth m.2 ≤ maxDepth) →
        ∃ t : MembersTail i,
          parseMembersTail bs i childDepth fuel = .done t ∧ t.members = ms ∧
            t.next = k + 1

/-- `complete_all`.  Strong induction on the shared fuel.  The value statement
carries the one-byte-weaker measure `2 * (length - i)`, which is what the tail's
`2 * (length - i) + 1` at `f + 1` hands its value call at `f`. -/
private theorem complete_all (bs : Bytes) (hlc : LiteralComplete bs)
    (hnc : NumberComplete bs) (hsc : StringComplete bs) :
    ∀ fuel, ValueCompleteAt bs fuel ∧ ElemsCompleteAt bs fuel ∧
      MembersCompleteAt bs fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · refine ⟨?_, ?_, ?_⟩
      · intro i depth hfuel v j hv hj hdepth hrun
        exfalso
        obtain ⟨b, hb, -⟩ := valueAt_startB hv
        have := length_gt_of_get? hb
        omega
      · intro i childDepth hfuel
        omega
      · intro i childDepth hfuel
        omega
    · have ihv := (ih m (by omega)).1
      have ihe := (ih m (by omega)).2.1
      have ihm := (ih m (by omega)).2.2
      refine ⟨?_, ?_, ?_⟩
      · -- values
        intro i depth hfuel v j hv hj hdepth hrun
        cases hv with
        | null hp =>
            have hb := hasPrefix_head_lit hp
            simp only [parseValue_succ, hb, isDigit]
            exact hlc i .null (i + 4) (ValueAt.null hp) (Or.inr (Or.inr rfl)) hrun
        | true hp =>
            have hb := hasPrefix_head_lit hp
            simp only [parseValue_succ, hb, isDigit]
            exact hlc i (.bool true) (i + 4) (ValueAt.true hp) (Or.inl rfl) hrun
        | false hp =>
            have hb := hasPrefix_head_lit hp
            simp only [parseValue_succ, hb, isDigit]
            exact hlc i (.bool false) (i + 5) (ValueAt.false hp) (Or.inr (Or.inl rfl)) hrun
        | number hn =>
            obtain ⟨b, hb, hhead⟩ := numberAt_head hn
            rcases hhead with hneg | hdig
            · subst hneg
              rw [parseValue_succ_minus bs i depth m hb]
              exact hnc i _ _ hn.2 hn rfl hj hrun
            · have hdig' : isDigit b = true := by simpa [isDigit, IsDigitB] using hdig
              rw [parseValue_succ_digit bs i depth m b hb hdig']
              exact hnc i _ _ hn.2 hn rfl hj hrun
        | string hs =>
            simp only [parseValue_succ, hs.1]
            exact hsc i _ _ hs hj
        | array hl hb hr =>
            obtain ⟨vs, k, hveq, hb, hr, hjeq⟩ :=
              valueAt_array_inv (ValueAt.array hl hb hr) hl
            rw [hveq] at hdepth ⊢
            rw [hjeq] at hj hrun ⊢
            have hdep' : depth + (1 + elemsDepth vs) ≤ maxDepth := by
              simpa [Value.depth] using hdepth
            have hdlt : ¬ depth ≥ maxDepth := by omega
            simp only [parseValue_succ, hl, if_neg hdlt]
            cases hb with
            | empty h0 =>
                simp only [h0]
                have hge := skipFrom_ge bs (i + 1)
                exact ⟨_, rfl, rfl, rfl⟩
            | elems he hk =>
                obtain ⟨v1, j1, hv1⟩ := elems_first_valueAt he
                obtain ⟨b1, hb1, hs1⟩ := valueAt_startB hv1
                have hne : bs[skipFrom bs (i + 1)]? ≠ some 0x5D := by
                  intro hc
                  rw [hc] at hb1
                  have hbeq : b1 = 0x5D := (Option.some.inj hb1).symm
                  subst hbeq
                  rw [valueStart_closeBracket] at hs1
                  exact Bool.noConfusion hs1
                have hiL : i < bs.length := length_gt_of_get? hl
                have hkL : k ≤ bs.length := by omega
                have hfuel2 : 2 * (bs.length - skipFrom bs (i + 1)) + 1 ≤ m := by
                  have hge := skipFrom_ge bs (i + 1)
                  omega
                have hdepth2 : ∀ w ∈ vs, (depth + 1) + Value.depth w ≤ maxDepth := by
                  intro w hw
                  have := value_depth_le_elemsDepth vs hw
                  omega
                obtain ⟨t, ht, htv, htn⟩ :=
                  ihe (skipFrom bs (i + 1)) (depth + 1) hfuel2 vs k he hkL hk hdepth2
                split
                · rename_i hc
                  exact absurd hc hne
                · simp only [ht]
                  exact ⟨_, congrArg Step.done (parsed_ext rfl rfl), by rw [htv], htn⟩
        | object hl hb hr =>
            obtain ⟨ms, k, hveq, hb, hr, hjeq⟩ :=
              valueAt_object_inv (ValueAt.object hl hb hr) hl
            rw [hveq] at hdepth ⊢
            rw [hjeq] at hj hrun ⊢
            have hdep' : depth + (1 + membersDepth ms) ≤ maxDepth := by
              simpa [Value.depth] using hdepth
            have hdlt : ¬ depth ≥ maxDepth := by omega
            simp only [parseValue_succ, hl, if_neg hdlt]
            cases hb with
            | empty h0 =>
                simp only [h0]
                have hge := skipFrom_ge bs (i + 1)
                exact ⟨_, rfl, rfl, rfl⟩
            | members hm hk =>
                obtain ⟨cs0, j0, hs0⟩ := members_first_stringAt hm
                have hne : bs[skipFrom bs (i + 1)]? ≠ some 0x7D := by
                  intro hc
                  have h0 := hs0.1
                  rw [hc] at h0
                  exact absurd (Option.some.inj h0) (by decide)
                have hiL : i < bs.length := length_gt_of_get? hl
                have hkL : k ≤ bs.length := by omega
                have hfuel2 : 2 * (bs.length - skipFrom bs (i + 1)) + 1 ≤ m := by
                  have hge := skipFrom_ge bs (i + 1)
                  omega
                have hdepth2 : ∀ x ∈ ms, (depth + 1) + Value.depth x.2 ≤ maxDepth := by
                  intro x hx
                  have := value_depth_le_membersDepth ms ⟨x.1, hx⟩
                  omega
                obtain ⟨t, ht, htm, htn⟩ :=
                  ihm (skipFrom bs (i + 1)) (depth + 1) hfuel2 ms k hm hkL hk hdepth2
                split
                · rename_i hc
                  exact absurd hc hne
                · simp only [ht]
                  exact ⟨_, congrArg Step.done (parsed_ext rfl rfl), by rw [htm], htn⟩
      · -- element tails
        intro i childDepth hfuel vs k he hkL hk hdepth
        obtain ⟨v, j1, j2, rest, rfl, hv, hsp, hcont⟩ := elems_head he
        rw [parseElemsTail_succ]
        have hdv : childDepth + Value.depth v ≤ maxDepth := hdepth v (by simp)
        have hfuelv : 2 * (bs.length - i) ≤ m := by omega
        have hj1L : j1 ≤ bs.length := by
          have h12 := hsp.1
          rcases hcont with ⟨-, hj2k⟩ | ⟨hcomma, -⟩
          · omega
          · have := length_gt_of_get? hcomma; omega
        have hrun : RunEndAt bs j1 := by
          rcases hcont with ⟨-, hj2k⟩ | ⟨hcomma, -⟩
          · exact runEndAt_of_spaceAt (by rwa [hj2k] at hsp) hk (by decide)
          · exact runEndAt_of_spaceAt hsp hcomma (by decide)
        obtain ⟨p, hp, hpv, hpn⟩ := ihv i childDepth hfuelv v j1 hv hj1L hdv hrun
        rcases hcont with ⟨hrnil, hj2k⟩ | ⟨hcomma, hrest⟩
        · subst rest
          rw [hj2k] at hsp
          have hskip : skipFrom bs j1 = k := skipFrom_eq_of_spaceAt hsp hk (by decide)
          simp only [hp, hpn, hskip, hk]
          have hile := valueAt_le_end hv
          have hjk := hsp.1
          exact ⟨⟨[p.value], k + 1, by omega⟩,
            congrArg Step.done (elemsTail_ext rfl rfl), by rw [hpv], rfl⟩
        · have hskip : skipFrom bs j1 = j2 := skipFrom_eq_of_spaceAt hsp hcomma (by decide)
          have hpcon := p.consumed
          rw [hpn] at hpcon
          have hkey : i + 2 ≤ j2 + 1 := by
            have h2 := hsp.1
            omega
          have hge : i + 2 ≤ skipFrom bs (j2 + 1) := by
            have h1 := skipFrom_ge bs (j2 + 1)
            omega
          have h2Lt : j2 < bs.length := length_gt_of_get? hcomma
          have hskL := skipFrom_le_length bs (j2 + 1) (by omega)
          have hfuel2 : 2 * (bs.length - skipFrom bs (j2 + 1)) + 1 ≤ m := by omega
          have hdepth2 : ∀ x ∈ rest, childDepth + Value.depth x ≤ maxDepth :=
            fun x hx => hdepth x (List.mem_cons_of_mem _ hx)
          have hpn' : skipFrom bs p.next = j2 := by rw [hpn, hskip]
          have heq : bs[skipFrom bs p.next]? = some 0x2C := by rw [hpn']; exact hcomma
          have hrest' : Elems .strict bs (skipFrom bs (skipFrom bs p.next + 1)) rest k := by
            rw [hpn']; exact hrest
          have hfuel2' : 2 * (bs.length - skipFrom bs (skipFrom bs p.next + 1)) + 1 ≤ m := by
            rw [hpn']; exact hfuel2
          obtain ⟨t, ht, htv, htn⟩ :=
            ihe (skipFrom bs (skipFrom bs p.next + 1)) childDepth hfuel2' rest k hrest' hkL hk
              hdepth2
          simp only [hp]
          simp only [heq]
          rw [ht]
          have hile := valueAt_le_end hv
          have hjk := hsp.1
          refine ⟨⟨p.value :: t.values, t.next, ?_⟩,
            congrArg Step.done (elemsTail_ext rfl rfl), by rw [hpv, htv], htn⟩
          have hm := t.moved
          have hge := skipFrom_ge bs (skipFrom bs p.next + 1)
          omega
      · -- member tails
        intro i childDepth hfuel ms k he hkL hk hdepth
        obtain ⟨nm, v, j1, jc, j3, j4, j5, rest, rfl, hkStr, hsp1, hcol, hsp2, hv,
          hsp3, hcont⟩ := members_head he
        rw [parseMembersTail_succ]
        have hdv : childDepth + Value.depth v ≤ maxDepth := hdepth (nm, v) (by simp)
        have hcolLt : jc < bs.length := length_gt_of_get? hcol
        have hj1L : j1 ≤ bs.length := by
          have := hsp1.1
          omega
        obtain ⟨kp, hkp, hkpv, hkpn⟩ := hsc i nm j1 hkStr hj1L
        have hskip1 : skipFrom bs j1 = jc := skipFrom_eq_of_spaceAt hsp1 hcol (by decide)
        have hskip2 : skipFrom bs (jc + 1) = j3 := skipFrom_of_spaceAt_value hsp2 hv
        have hvalfuel : 2 * (bs.length - j3) ≤ m := by
          have h1 := hsp1.1
          have h2 := hsp2.1
          have hkpc := kp.consumed
          rw [hkpn] at hkpc
          omega
        have hj4L : j4 ≤ bs.length := by
          have h45 := hsp3.1
          rcases hcont with ⟨-, hj5k⟩ | ⟨hcomma, -⟩
          · omega
          · have := length_gt_of_get? hcomma; omega
        have hrun : RunEndAt bs j4 := by
          rcases hcont with ⟨-, hj5k⟩ | ⟨hcomma, -⟩
          · exact runEndAt_of_spaceAt (by rwa [hj5k] at hsp3) hk (by decide)
          · exact runEndAt_of_spaceAt hsp3 hcomma (by decide)
        obtain ⟨p, hp, hpv, hpn⟩ :=
          ihv j3 childDepth hvalfuel v j4 hv hj4L hdv hrun
        rcases hcont with ⟨hrnil, hj5k⟩ | ⟨hcomma, hrest⟩
        · subst rest
          rw [hj5k] at hsp3
          have hskip3 : skipFrom bs j4 = k := skipFrom_eq_of_spaceAt hsp3 hk (by decide)
          have hpn1 : skipFrom bs kp.next = jc := by rw [hkpn, hskip1]
          have hidx : skipFrom bs (skipFrom bs kp.next + 1) = j3 := by
            rw [hkpn, hskip1, hskip2]
          have hv' : ValueAt .strict bs (skipFrom bs (skipFrom bs kp.next + 1)) v j4 := by
            rw [hidx]; exact hv
          have hf' : 2 * (bs.length - skipFrom bs (skipFrom bs kp.next + 1)) ≤ m := by
            rw [hidx]; exact hvalfuel
          obtain ⟨p, hp, hpv, hpn⟩ :=
            ihv (skipFrom bs (skipFrom bs kp.next + 1)) childDepth hf' v j4 hv' hj4L hdv hrun
          have heqColon : bs[skipFrom bs kp.next]? = some 0x3A := by rw [hpn1]; exact hcol
          have hpn2 : skipFrom bs p.next = k := by rw [hpn, hskip3]
          have heqClose : bs[skipFrom bs p.next]? = some 0x7D := by rw [hpn2]; exact hk
          simp only [hkStr.1, hkp, hkpv]
          simp only [heqColon, hp, heqClose]
          exact ⟨⟨[(nm, p.value)], skipFrom bs p.next + 1, by
              have hpc := p.consumed
              have hge := skipFrom_ge bs p.next
              have hkpc := kp.consumed
              rw [hkpn] at hkpc
              have h1 := hsp1.1
              have h2 := hsp2.1
              omega⟩,
            congrArg Step.done (membersTail_ext rfl rfl), by rw [hpv],
            by show skipFrom bs p.next + 1 = k + 1; rw [hpn2]⟩
        · have hskip3 : skipFrom bs j4 = j5 := skipFrom_eq_of_spaceAt hsp3 hcomma (by decide)
          have hpcon := p.consumed
          rw [hpn] at hpcon
          have hkey : i + 2 ≤ j3 := by
            have h2 := hsp1.1
            have h3 := hsp2.1
            have hkpc := kp.consumed
            rw [hkpn] at hkpc
            omega
          have hge : i + 2 ≤ skipFrom bs (j5 + 1) := by
            have h1 := skipFrom_ge bs (j5 + 1)
            have h3 := hsp3.1
            have h4 := valueAt_le_end hv
            omega
          have h5Lt : j5 < bs.length := length_gt_of_get? hcomma
          have hskL := skipFrom_le_length bs (j5 + 1) (by omega)
          have hfuel2 : 2 * (bs.length - skipFrom bs (j5 + 1)) + 1 ≤ m := by omega
          have hdepth2 : ∀ x ∈ rest, childDepth + Value.depth x.2 ≤ maxDepth :=
            fun x hx => hdepth x (List.mem_cons_of_mem _ hx)
          have hpn1 : skipFrom bs kp.next = jc := by rw [hkpn, hskip1]
          have hidx : skipFrom bs (skipFrom bs kp.next + 1) = j3 := by
            rw [hkpn, hskip1, hskip2]
          have hv' : ValueAt .strict bs (skipFrom bs (skipFrom bs kp.next + 1)) v j4 := by
            rw [hidx]; exact hv
          have hf' : 2 * (bs.length - skipFrom bs (skipFrom bs kp.next + 1)) ≤ m := by
            rw [hidx]; exact hvalfuel
          obtain ⟨p, hp, hpv, hpn⟩ :=
            ihv (skipFrom bs (skipFrom bs kp.next + 1)) childDepth hf' v j4 hv' hj4L hdv hrun
          have heqColon : bs[skipFrom bs kp.next]? = some 0x3A := by rw [hpn1]; exact hcol
          have hpn2 : skipFrom bs p.next = j5 := by rw [hpn, hskip3]
          have heqComma : bs[skipFrom bs p.next]? = some 0x2C := by rw [hpn2]; exact hcomma
          have hidx2 : skipFrom bs (skipFrom bs p.next + 1) = skipFrom bs (j5 + 1) := by
            rw [hpn, hskip3]
          have hrest' : Members .strict bs (skipFrom bs (skipFrom bs p.next + 1)) rest k := by
            rw [hidx2]; exact hrest
          have hfuel2' : 2 * (bs.length - skipFrom bs (skipFrom bs p.next + 1)) + 1 ≤ m := by
            rw [hidx2]; exact hfuel2
          obtain ⟨t, ht, htm, htn⟩ :=
            ihm (skipFrom bs (skipFrom bs p.next + 1)) childDepth hfuel2' rest k hrest' hkL hk
              hdepth2
          simp only [hkStr.1, hkp, hkpv]
          simp only [heqColon, hp, heqComma, ht]
          have hile := stringAt_le hkStr
          have hjk1 := hsp1.1
          have hjk2 := hsp2.1
          have hjk3 := valueAt_le_end hv
          have hjk4 := hsp3.1
          refine ⟨⟨(nm, p.value) :: t.members, t.next, ?_⟩,
            congrArg Step.done (membersTail_ext rfl rfl), by rw [hpv, htm], htn⟩
          have hm := t.moved
          omega


/-! ## Done-or-depth completeness (conditional on the leaves) -/

private def ValueDoneOrDepthAt (bs : Bytes) (fuel : Nat) : Prop :=
  ∀ (i depth : Nat), 2 * (bs.length - i) ≤ fuel →
    ∀ (v : Value) (j : Nat), ValueAt .strict bs i v j → j ≤ bs.length →
      RunEndAt bs j →
      (∃ p : Parsed i, parseValue bs i depth fuel = .done p ∧ p.value = v ∧ p.next = j) ∨
        ∃ o : Nat, parseValue bs i depth fuel = .depth o

private def ElemsDoneOrDepthAt (bs : Bytes) (fuel : Nat) : Prop :=
  ∀ (i childDepth : Nat), 2 * (bs.length - i) + 1 ≤ fuel →
    ∀ (vs : List Value) (k : Nat), Elems .strict bs i vs k → k ≤ bs.length →
      bs[k]? = some 0x5D →
      (∃ t : ElemsTail i, parseElemsTail bs i childDepth fuel = .done t ∧
        t.values = vs ∧ t.next = k + 1) ∨
        ∃ o : Nat, parseElemsTail bs i childDepth fuel = .depth o

private def MembersDoneOrDepthAt (bs : Bytes) (fuel : Nat) : Prop :=
  ∀ (i childDepth : Nat), 2 * (bs.length - i) + 1 ≤ fuel →
    ∀ (ms : List (List Nat × Value)) (k : Nat), Members .strict bs i ms k →
      k ≤ bs.length → bs[k]? = some 0x7D →
      (∃ t : MembersTail i, parseMembersTail bs i childDepth fuel = .done t ∧
        t.members = ms ∧ t.next = k + 1) ∨
        ∃ o : Nat, parseMembersTail bs i childDepth fuel = .depth o

private theorem complete_all_or_depth (bs : Bytes) (hlc : LiteralComplete bs)
    (hnc : NumberComplete bs) (hsc : StringComplete bs) :
    ∀ fuel, ValueDoneOrDepthAt bs fuel ∧ ElemsDoneOrDepthAt bs fuel ∧
      MembersDoneOrDepthAt bs fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · refine ⟨?_, ?_, ?_⟩
      · intro i depth hfuel v j hv hj hrun
        exfalso
        obtain ⟨b, hb, -⟩ := valueAt_startB hv
        have := length_gt_of_get? hb
        omega
      · intro i childDepth hfuel
        omega
      · intro i childDepth hfuel
        omega
    · have ihv := (ih m (by omega)).1
      have ihe := (ih m (by omega)).2.1
      have ihm := (ih m (by omega)).2.2
      refine ⟨?_, ?_, ?_⟩
      · -- values
        intro i depth hfuel v j hv hj hrun
        by_cases hfit : depth + Value.depth v ≤ maxDepth
        · exact Or.inl ((complete_all bs hlc hnc hsc (m + 1)).1 i depth hfuel v j hv hj
            hfit hrun)
        · cases hv with
          | null hp =>
              have hb := hasPrefix_head_lit hp
              simp only [parseValue_succ, hb, isDigit]
              exact Or.inl (hlc i .null (i + 4) (ValueAt.null hp) (Or.inr (Or.inr rfl)) hrun)
          | true hp =>
              have hb := hasPrefix_head_lit hp
              simp only [parseValue_succ, hb, isDigit]
              exact Or.inl (hlc i (.bool true) (i + 4) (ValueAt.true hp) (Or.inl rfl) hrun)
          | false hp =>
              have hb := hasPrefix_head_lit hp
              simp only [parseValue_succ, hb, isDigit]
              exact Or.inl (hlc i (.bool false) (i + 5) (ValueAt.false hp) (Or.inr (Or.inl rfl))
                hrun)
          | number hn =>
              obtain ⟨b, hb, hhead⟩ := numberAt_head hn
              rcases hhead with hneg | hdig
              · subst hneg
                rw [parseValue_succ_minus bs i depth m hb]
                exact Or.inl (hnc i _ _ hn.2 hn rfl hj hrun)
              · have hdig' : isDigit b = true := by simpa [isDigit, IsDigitB] using hdig
                rw [parseValue_succ_digit bs i depth m b hb hdig']
                exact Or.inl (hnc i _ _ hn.2 hn rfl hj hrun)
          | string hs =>
              simp only [parseValue_succ, hs.1]
              exact Or.inl (hsc i _ _ hs hj)
          | array hl hb hr =>
              obtain ⟨vs, k, hveq, hb, hr, hjeq⟩ :=
                valueAt_array_inv (ValueAt.array hl hb hr) hl
              rw [hveq] at ⊢
              rw [hjeq] at hj hrun ⊢
              by_cases hd : depth ≥ maxDepth
              · exact Or.inr ⟨i, by simp only [parseValue_succ, hl, if_pos hd]⟩
              · simp only [parseValue_succ, hl, if_neg hd]
                cases hb with
                | empty h0 =>
                    simp only [h0]
                    exact Or.inl ⟨_, rfl, rfl, rfl⟩
                | elems he hk =>
                    obtain ⟨v1, j1, hv1⟩ := elems_first_valueAt he
                    obtain ⟨b1, hb1, hs1⟩ := valueAt_startB hv1
                    have hne : bs[skipFrom bs (i + 1)]? ≠ some 0x5D := by
                      intro hc
                      rw [hc] at hb1
                      have hbeq : b1 = 0x5D := (Option.some.inj hb1).symm
                      subst hbeq
                      rw [valueStart_closeBracket] at hs1
                      exact Bool.noConfusion hs1
                    have hiL : i < bs.length := length_gt_of_get? hl
                    have hkL : k ≤ bs.length := by omega
                    have hfuel2 : 2 * (bs.length - skipFrom bs (i + 1)) + 1 ≤ m := by
                      have hge := skipFrom_ge bs (i + 1)
                      omega
                    rcases ihe (skipFrom bs (i + 1)) (depth + 1) hfuel2 vs k he hkL hk with
                      ⟨t, ht, htv, htn⟩ | ⟨o, ho⟩
                    · split
                      · rename_i hc
                        exact absurd hc hne
                      · simp only [ht]
                        exact Or.inl ⟨_, congrArg Step.done (parsed_ext rfl rfl),
                          by rw [htv], htn⟩
                    · simp only [ho]
                      exact Or.inr ⟨o, rfl⟩
          | object hl hb hr =>
              obtain ⟨ms, k, hveq, hb, hr, hjeq⟩ :=
                valueAt_object_inv (ValueAt.object hl hb hr) hl
              rw [hveq] at ⊢
              rw [hjeq] at hj hrun ⊢
              by_cases hd : depth ≥ maxDepth
              · exact Or.inr ⟨i, by simp only [parseValue_succ, hl, if_pos hd]⟩
              · simp only [parseValue_succ, hl, if_neg hd]
                cases hb with
                | empty h0 =>
                    simp only [h0]
                    exact Or.inl ⟨_, rfl, rfl, rfl⟩
                | members hm hk =>
                    obtain ⟨cs0, j0, hs0⟩ := members_first_stringAt hm
                    have hne : bs[skipFrom bs (i + 1)]? ≠ some 0x7D := by
                      intro hc
                      have h0 := hs0.1
                      rw [hc] at h0
                      exact absurd (Option.some.inj h0) (by decide)
                    have hiL : i < bs.length := length_gt_of_get? hl
                    have hkL : k ≤ bs.length := by omega
                    have hfuel2 : 2 * (bs.length - skipFrom bs (i + 1)) + 1 ≤ m := by
                      have hge := skipFrom_ge bs (i + 1)
                      omega
                    rcases ihm (skipFrom bs (i + 1)) (depth + 1) hfuel2 ms k hm hkL hk with
                      ⟨t, ht, htm, htn⟩ | ⟨o, ho⟩
                    · split
                      · rename_i hc
                        exact absurd hc hne
                      · simp only [ht]
                        exact Or.inl ⟨_, congrArg Step.done (parsed_ext rfl rfl),
                          by rw [htm], htn⟩
                    · simp only [ho]
                      exact Or.inr ⟨o, rfl⟩
      · -- element tails
        intro i childDepth hfuel vs k he hkL hk
        by_cases hall : ∀ v ∈ vs, childDepth + Value.depth v ≤ maxDepth
        · exact Or.inl ((complete_all bs hlc hnc hsc (m + 1)).2.1 i childDepth hfuel vs k he
            hkL hk hall)
        · obtain ⟨v, j1, j2, rest, rfl, hv, hsp, hcont⟩ := elems_head he
          rw [parseElemsTail_succ]
          have hfuelv : 2 * (bs.length - i) ≤ m := by omega
          have hj1L : j1 ≤ bs.length := by
            have h12 := hsp.1
            rcases hcont with ⟨-, hj2k⟩ | ⟨hcomma, -⟩
            · omega
            · have := length_gt_of_get? hcomma; omega
          have hrun : RunEndAt bs j1 := by
            rcases hcont with ⟨-, hj2k⟩ | ⟨hcomma, -⟩
            · exact runEndAt_of_spaceAt (by rwa [hj2k] at hsp) hk (by decide)
            · exact runEndAt_of_spaceAt hsp hcomma (by decide)
          rcases ihv i childDepth hfuelv v j1 hv hj1L hrun with
            ⟨p, hp, hpv, hpn⟩ | ⟨o, ho⟩
          · rcases hcont with ⟨hrnil, hj2k⟩ | ⟨hcomma, hrest⟩
            · subst rest
              rw [hj2k] at hsp
              have hskip : skipFrom bs j1 = k := skipFrom_eq_of_spaceAt hsp hk (by decide)
              simp only [hp, hpn, hskip, hk]
              have hile := valueAt_le_end hv
              have hjk := hsp.1
              exact Or.inl ⟨⟨[p.value], k + 1, by omega⟩,
                congrArg Step.done (elemsTail_ext rfl rfl), by rw [hpv], rfl⟩
            · have hskip : skipFrom bs j1 = j2 := skipFrom_eq_of_spaceAt hsp hcomma (by decide)
              have hpcon := p.consumed
              rw [hpn] at hpcon
              have hkey : i + 2 ≤ j2 + 1 := by
                have h2 := hsp.1
                omega
              have hge : i + 2 ≤ skipFrom bs (j2 + 1) := by
                have h1 := skipFrom_ge bs (j2 + 1)
                omega
              have h2Lt : j2 < bs.length := length_gt_of_get? hcomma
              have hskL := skipFrom_le_length bs (j2 + 1) (by omega)
              have hfuel2 : 2 * (bs.length - skipFrom bs (j2 + 1)) + 1 ≤ m := by omega
              have hpn' : skipFrom bs p.next = j2 := by rw [hpn, hskip]
              have heq : bs[skipFrom bs p.next]? = some 0x2C := by rw [hpn']; exact hcomma
              have hrest' : Elems .strict bs (skipFrom bs (skipFrom bs p.next + 1)) rest k := by
                rw [hpn']; exact hrest
              have hfuel2' : 2 * (bs.length - skipFrom bs (skipFrom bs p.next + 1)) + 1 ≤ m := by
                rw [hpn']; exact hfuel2
              rcases ihe (skipFrom bs (skipFrom bs p.next + 1)) childDepth hfuel2' rest k
                hrest' hkL hk with ⟨t, ht, htv, htn⟩ | ⟨o, ho⟩
              · simp only [hp]
                simp only [heq]
                rw [ht]
                have hile := valueAt_le_end hv
                have hjk := hsp.1
                refine Or.inl ⟨⟨p.value :: t.values, t.next, ?_⟩,
                  congrArg Step.done (elemsTail_ext rfl rfl), by rw [hpv, htv], htn⟩
                have hm := t.moved
                have hge' := skipFrom_ge bs (skipFrom bs p.next + 1)
                omega
              · simp only [hp]
                simp only [heq]
                simp only [ho]
                exact Or.inr ⟨o, rfl⟩
          · simp only [ho]
            exact Or.inr ⟨o, rfl⟩
      · -- member tails
        intro i childDepth hfuel ms k he hkL hk
        by_cases hall : ∀ x ∈ ms, childDepth + Value.depth x.2 ≤ maxDepth
        · exact Or.inl ((complete_all bs hlc hnc hsc (m + 1)).2.2 i childDepth hfuel ms k he
            hkL hk hall)
        · obtain ⟨nm, v, j1, jc, j3, j4, j5, rest, rfl, hkStr, hsp1, hcol, hsp2, hv,
            hsp3, hcont⟩ := members_head he
          rw [parseMembersTail_succ]
          have hcolLt : jc < bs.length := length_gt_of_get? hcol
          have hj1L : j1 ≤ bs.length := by
            have := hsp1.1
            omega
          obtain ⟨kp, hkp, hkpv, hkpn⟩ := hsc i nm j1 hkStr hj1L
          have hskip1 : skipFrom bs j1 = jc := skipFrom_eq_of_spaceAt hsp1 hcol (by decide)
          have hskip2 : skipFrom bs (jc + 1) = j3 := skipFrom_of_spaceAt_value hsp2 hv
          have hvalfuel : 2 * (bs.length - j3) ≤ m := by
            have h1 := hsp1.1
            have h2 := hsp2.1
            have hkpc := kp.consumed
            rw [hkpn] at hkpc
            omega
          have hj4L : j4 ≤ bs.length := by
            have h45 := hsp3.1
            rcases hcont with ⟨-, hj5k⟩ | ⟨hcomma, -⟩
            · omega
            · have := length_gt_of_get? hcomma; omega
          have hrun : RunEndAt bs j4 := by
            rcases hcont with ⟨-, hj5k⟩ | ⟨hcomma, -⟩
            · exact runEndAt_of_spaceAt (by rwa [hj5k] at hsp3) hk (by decide)
            · exact runEndAt_of_spaceAt hsp3 hcomma (by decide)
          have hpn1 : skipFrom bs kp.next = jc := by rw [hkpn, hskip1]
          have hidx : skipFrom bs (skipFrom bs kp.next + 1) = j3 := by
            rw [hkpn, hskip1, hskip2]
          have hv' : ValueAt .strict bs (skipFrom bs (skipFrom bs kp.next + 1)) v j4 := by
            rw [hidx]; exact hv
          have hf' : 2 * (bs.length - skipFrom bs (skipFrom bs kp.next + 1)) ≤ m := by
            rw [hidx]; exact hvalfuel
          have heqColon : bs[skipFrom bs kp.next]? = some 0x3A := by rw [hpn1]; exact hcol
          rcases ihv (skipFrom bs (skipFrom bs kp.next + 1)) childDepth hf' v j4 hv' hj4L hrun
            with ⟨p, hp, hpv, hpn⟩ | ⟨o, ho⟩
          · rcases hcont with ⟨hrnil, hj5k⟩ | ⟨hcomma, hrest⟩
            · subst rest
              rw [hj5k] at hsp3
              have hskip3 : skipFrom bs j4 = k := skipFrom_eq_of_spaceAt hsp3 hk (by decide)
              have hpn2 : skipFrom bs p.next = k := by rw [hpn, hskip3]
              have heqClose : bs[skipFrom bs p.next]? = some 0x7D := by rw [hpn2]; exact hk
              simp only [hkStr.1, hkp, hkpv]
              simp only [heqColon, hp, heqClose]
              exact Or.inl ⟨⟨[(nm, p.value)], skipFrom bs p.next + 1, by
                  have hpc := p.consumed
                  have hge := skipFrom_ge bs p.next
                  have hkpc := kp.consumed
                  rw [hkpn] at hkpc
                  have h1 := hsp1.1
                  have h2 := hsp2.1
                  omega⟩,
                congrArg Step.done (membersTail_ext rfl rfl), by rw [hpv],
                by show skipFrom bs p.next + 1 = k + 1; rw [hpn2]⟩
            · have hskip3 : skipFrom bs j4 = j5 := skipFrom_eq_of_spaceAt hsp3 hcomma (by decide)
              have hpcon := p.consumed
              rw [hpn] at hpcon
              have hkey : i + 2 ≤ j3 := by
                have h2 := hsp1.1
                have h3 := hsp2.1
                have hkpc := kp.consumed
                rw [hkpn] at hkpc
                omega
              have hge : i + 2 ≤ skipFrom bs (j5 + 1) := by
                have h1 := skipFrom_ge bs (j5 + 1)
                have h3 := hsp3.1
                have h4 := valueAt_le_end hv
                omega
              have h5Lt : j5 < bs.length := length_gt_of_get? hcomma
              have hskL := skipFrom_le_length bs (j5 + 1) (by omega)
              have hfuel2 : 2 * (bs.length - skipFrom bs (j5 + 1)) + 1 ≤ m := by omega
              have hpn2 : skipFrom bs p.next = j5 := by rw [hpn, hskip3]
              have heqComma : bs[skipFrom bs p.next]? = some 0x2C := by rw [hpn2]; exact hcomma
              have hidx2 : skipFrom bs (skipFrom bs p.next + 1) = skipFrom bs (j5 + 1) := by
                rw [hpn, hskip3]
              have hrest' : Members .strict bs (skipFrom bs (skipFrom bs p.next + 1)) rest k := by
                rw [hidx2]; exact hrest
              have hfuel2' : 2 * (bs.length - skipFrom bs (skipFrom bs p.next + 1)) + 1 ≤ m := by
                rw [hidx2]; exact hfuel2
              rcases ihm (skipFrom bs (skipFrom bs p.next + 1)) childDepth hfuel2' rest k
                hrest' hkL hk with ⟨t, ht, htm, htn⟩ | ⟨o, ho⟩
              · simp only [hkStr.1, hkp, hkpv]
                simp only [heqColon, hp, heqComma, ht]
                have hile := stringAt_le hkStr
                have hjk1 := hsp1.1
                have hjk2 := hsp2.1
                have hjk3 := valueAt_le_end hv
                have hjk4 := hsp3.1
                refine Or.inl ⟨⟨(nm, p.value) :: t.members, t.next, ?_⟩,
                  congrArg Step.done (membersTail_ext rfl rfl), by rw [hpv, htm], htn⟩
                have hm := t.moved
                omega
              · simp only [hkStr.1, hkp, hkpv]
                simp only [heqColon, hp, heqComma]
                simp only [ho]
                exact Or.inr ⟨o, rfl⟩
          · simp only [hkStr.1, hkp, hkpv]
            simp only [heqColon, ho]
            exact Or.inr ⟨o, rfl⟩

/-! ## The exported completeness contracts -/

/-- Every value the strict grammar derives at `i`, ending at `j` with a run-end
byte after it, is what the value recursion returns at the same end, provided the
fuel dominates the remaining input and the depth budget is respected. -/
theorem parseValue_complete {bs : Bytes} (hlc : LiteralComplete bs)
    (hnc : NumberComplete bs) (hsc : StringComplete bs)
    (i depth fuel : Nat) (hfuel : 2 * (bs.length - i) + 1 ≤ fuel) :
    ∀ (v : Value) (j : Nat), ValueAt .strict bs i v j → j ≤ bs.length →
      depth + Value.depth v ≤ maxDepth → RunEndAt bs j →
        ∃ p : Parsed i,
          parseValue bs i depth fuel = .done p ∧ p.value = v ∧ p.next = j := by
  intro v j hv hj hdepth hrun
  exact (complete_all bs hlc hnc hsc fuel).1 i depth (by omega) v j hv hj hdepth hrun

/-- Every element list the strict grammar derives at `i`, closed by `]` at `k`,
is what the element tail returns, with the same values and the cursor past the
bracket. -/
theorem parseElemsTail_complete {bs : Bytes} (hlc : LiteralComplete bs)
    (hnc : NumberComplete bs) (hsc : StringComplete bs)
    (i childDepth fuel : Nat) (hfuel : 2 * (bs.length - i) + 1 ≤ fuel) :
    ∀ (vs : List Value) (k : Nat), Elems .strict bs i vs k → k ≤ bs.length →
      bs[k]? = some 0x5D →
      (∀ v ∈ vs, childDepth + Value.depth v ≤ maxDepth) →
        ∃ t : ElemsTail i,
          parseElemsTail bs i childDepth fuel = .done t ∧ t.values = vs ∧
            t.next = k + 1 := by
  intro vs k he hkL hk hdepth
  exact (complete_all bs hlc hnc hsc fuel).2.1 i childDepth hfuel vs k he hkL hk hdepth

/-- Every member list the strict grammar derives at `i`, closed by `}` at `k`, is
what the member tail returns, with the same members and the cursor past the
brace. -/
theorem parseMembersTail_complete {bs : Bytes} (hlc : LiteralComplete bs)
    (hnc : NumberComplete bs) (hsc : StringComplete bs)
    (i childDepth fuel : Nat) (hfuel : 2 * (bs.length - i) + 1 ≤ fuel) :
    ∀ (ms : List (List Nat × Value)) (k : Nat), Members .strict bs i ms k →
      k ≤ bs.length → bs[k]? = some 0x7D →
      (∀ m ∈ ms, childDepth + Value.depth m.2 ≤ maxDepth) →
        ∃ t : MembersTail i,
          parseMembersTail bs i childDepth fuel = .done t ∧ t.members = ms ∧
            t.next = k + 1 := by
  intro ms k hm hkL hk hdepth
  exact (complete_all bs hlc hnc hsc fuel).2.2 i childDepth hfuel ms k hm hkL hk hdepth

/-- The document corollary: an accepted strict text within the depth limit is
the fused parser's result, at `docFuel`. -/
theorem fusedParse_complete_leaves {bs : Bytes} (h : LeavesComplete bs) {v : Value}
    (htext : StrictText bs v) (hdepth : Value.depth v ≤ maxDepth) :
    fusedParse bs = .ok v := by
  obtain ⟨hlc, hnc, hsc⟩ := h
  obtain ⟨i, j, hi, hv, hj⟩ := htext
  have hrun : RunEndAt bs j := runEndAt_of_skipFrom_length hj
  have hile : i ≤ bs.length := by
    rw [← hi]
    exact skipFrom_le_length bs 0 (Nat.zero_le _)
  have hjL : j ≤ bs.length := by
    rw [← hj]
    exact skipFrom_ge bs j
  have hfuel : 2 * (bs.length - i) ≤ docFuel bs := by
    unfold docFuel
    omega
  obtain ⟨p, hp, hpv, hpn⟩ :=
    (complete_all bs hlc hnc hsc (docFuel bs)).1 i 0 hfuel v j hv hjL
      (by omega) hrun
  unfold fusedParse fusedParseWith
  rw [hi]
  dsimp only
  simp only [hp]
  rw [hpn, hj]
  simp [hpv]


/-- The conditional text result: a strict text either parses, or the first
over-limit container yields the depth verdict. -/
theorem fusedParse_text_of_leaves {bs : Bytes} {v : Value} (h : LeavesComplete bs)
    (htext : StrictText bs v) :
    fusedParse bs = .ok v ∨ ∃ o : Nat, fusedParse bs = .depthExceeded o := by
  obtain ⟨hlc, hnc, hsc⟩ := h
  have htext' : StrictText bs v := htext
  obtain ⟨i, j, hi, hv, hj⟩ := htext
  have hrun : RunEndAt bs j := runEndAt_of_skipFrom_length hj
  have hjL : j ≤ bs.length := by
    rw [← hj]
    exact skipFrom_ge bs j
  have hile : i ≤ bs.length := by
    rw [← hi]
    exact skipFrom_le_length bs 0 (Nat.zero_le _)
  have hfuel : 2 * (bs.length - i) ≤ docFuel bs := by
    unfold docFuel
    omega
  rcases (complete_all_or_depth bs hlc hnc hsc (docFuel bs)).1 i 0 hfuel v j hv hjL hrun with
    ⟨p, hp, hpv, hpn⟩ | ⟨o, ho⟩
  · unfold fusedParse fusedParseWith
    rw [hi]
    dsimp only
    simp only [hp]
    rw [hpn, hj]
    simp [hpv]
  · have hutf : strictUtf8 bs = true := strictUtf8_of_strictText htext'
    unfold fusedParse fusedParseWith
    rw [hi]
    dsimp only
    simp only [ho]
    exact Or.inr ⟨o, by simp [resolveDepth, hutf]⟩


/-! ## Axioms and concrete witnesses -/

#print axioms parseValue_complete
#print axioms parseElemsTail_complete
#print axioms parseMembersTail_complete
#print axioms fusedParse_complete_leaves
#print axioms fusedParse_text_of_leaves

end Zjson.ParserProof.ModelFused
