/-
# The exact-form pre-scan is sound

`exactForm` answers for a document of at most `tinyBound` bytes whose
whitespace-trimmed byte list is exactly `[]`, `{}`, `""`, `true`, `false` or
`null`.  This module proves that answer is the single pass's: the trimmed form
is a strict text of the document, and its value's nesting depth is at most one,
so `FusedComplete` accepts the document with that value.

The bridge from the trimmed list to the byte positions `ValueAt` reads is the
list arithmetic of `trimFront` and `trimBack`: the document is a whitespace
prefix, the form, and a whitespace tail, so `skipFrom` starts exactly at the
form and its run after the form ends exactly at the document's end.
-/
import Zjson.ParserProof.ModelFused.CoreContracts

set_option autoImplicit false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## Whitespace on the list view -/

/-- Every byte of a list is JSON whitespace. -/
def allSpace (l : List UInt8) : Prop := ∀ b ∈ l, IsSpaceB b = true

/-- The length of the leading whitespace run of a list: the number of bytes
`trimFront` drops. -/
def leadSpaces : List UInt8 → Nat
  | [] => 0
  | b :: t => if IsSpaceB b then leadSpaces t + 1 else 0

theorem allSpace_head {b : UInt8} {t : List UInt8} (h : allSpace (b :: t)) :
    IsSpaceB b = true :=
  h b (by simp)

theorem allSpace_tail {b : UInt8} {t : List UInt8} (h : allSpace (b :: t)) :
    allSpace t := by
  intro x hx
  exact h x (List.mem_cons_of_mem b hx)

theorem allSpace_cons {b : UInt8} {t : List UInt8} (hb : IsSpaceB b = true)
    (ht : allSpace t) : allSpace (b :: t) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb
  · exact ht x hx

theorem allSpace_nil : allSpace [] := by
  intro b hb
  exact absurd hb (by simp)

theorem allSpace_reverse {l : List UInt8} (h : allSpace l) : allSpace l.reverse := by
  intro b hb
  exact h b (by simpa using hb)

/-! ## `trimFront` and `leadSpaces` -/

theorem trimFront_append_of_allSpace {pre : List UInt8} (h : allSpace pre)
    (l : List UInt8) : trimFront (pre ++ l) = trimFront l := by
  induction pre with
  | nil => rfl
  | cons b t ih =>
      have hb : IsSpaceB b = true := allSpace_head h
      have ht : allSpace t := allSpace_tail h
      have h2 : trimFront (b :: (t ++ l)) = trimFront (t ++ l) := by
        simp [trimFront, hb]
      rw [List.cons_append, h2, ih ht]

theorem trimFront_eq_drop_leadSpaces (l : List UInt8) :
    trimFront l = l.drop (leadSpaces l) := by
  induction l with
  | nil => rfl
  | cons b t ih =>
      by_cases hb : IsSpaceB b = true
      · have hls : leadSpaces (b :: t) = leadSpaces t + 1 := by simp [leadSpaces, hb]
        have h2 : trimFront (b :: t) = trimFront t := by simp [trimFront, hb]
        rw [hls, List.drop_succ_cons, ← ih, h2]
      · have hls : leadSpaces (b :: t) = 0 := by simp [leadSpaces, hb]
        have h2 : trimFront (b :: t) = b :: t := by simp [trimFront, hb]
        rw [hls, List.drop_zero, h2]

/-- The leading whitespace run is a prefix: the document's list is some
whitespace followed by `trimFront` of it. -/
theorem trimFront_spec (l : List UInt8) :
    ∃ pre, allSpace pre ∧ l = pre ++ trimFront l := by
  induction l with
  | nil => exact ⟨[], allSpace_nil, rfl⟩
  | cons b t ih =>
      by_cases hb : IsSpaceB b = true
      · obtain ⟨pre, hpre, heq⟩ := ih
        refine ⟨b :: pre, allSpace_cons hb hpre, ?_⟩
        have h1 : trimFront (b :: t) = trimFront t := by simp [trimFront, hb]
        rw [h1, List.cons_append, ← heq]
      · refine ⟨[], allSpace_nil, ?_⟩
        have h1 : trimFront (b :: t) = b :: t := by simp [trimFront, hb]
        rw [h1, List.nil_append]

/-- The trailing whitespace run is a suffix: the document's list is `trimBack`
of it followed by some whitespace. -/
theorem trimBack_spec (l : List UInt8) :
    ∃ post, allSpace post ∧ l = trimBack l ++ post := by
  obtain ⟨pre, hpre, heq⟩ := trimFront_spec l.reverse
  refine ⟨pre.reverse, allSpace_reverse hpre, ?_⟩
  have h2 : l = (trimFront l.reverse).reverse ++ pre.reverse := by
    have h3 := congrArg List.reverse heq
    simpa [List.reverse_append] using h3
  simpa only [trimBack] using h2

/-- The document's list is a whitespace prefix, its trimmed form, and a
whitespace tail. -/
theorem trimmed_spec_all (bs : Bytes) :
    ∃ pre post, allSpace pre ∧ allSpace post ∧
      bs.toList = pre ++ trimFront (trimBack bs.toList) ++ post := by
  obtain ⟨pre, hpre, heq1⟩ := trimFront_spec (trimBack bs.toList)
  obtain ⟨post, hpost, heq2⟩ := trimBack_spec bs.toList
  refine ⟨pre, post, hpre, hpost, ?_⟩
  calc bs.toList = trimBack bs.toList ++ post := heq2
    _ = (pre ++ trimFront (trimBack bs.toList)) ++ post := congrArg (fun x => x ++ post) heq1
    _ = pre ++ trimFront (trimBack bs.toList) ++ post := rfl

/-! ## `leadSpaces` and `skipFrom` -/

theorem leadSpaces_append_of_allSpace {pre : List UInt8} (h : allSpace pre)
    (l : List UInt8) : leadSpaces (pre ++ l) = pre.length + leadSpaces l := by
  induction pre with
  | nil => simp
  | cons b t ih =>
      have hb : IsSpaceB b = true := allSpace_head h
      have ht : allSpace t := allSpace_tail h
      have h1 : leadSpaces (b :: (t ++ l)) = leadSpaces (t ++ l) + 1 := by
        simp [leadSpaces, hb]
      rw [List.cons_append, h1, ih ht, List.length_cons]
      omega

theorem leadSpaces_cons_of_nonspace {b : UInt8} {t l : List UInt8}
    (hb : IsSpaceB b = false) : leadSpaces ((b :: t) ++ l) = 0 := by
  simp [leadSpaces, hb]

theorem spaceRun_eq_leadSpaces (bs : Bytes) : spaceRun bs = leadSpaces bs.toList := by
  induction bs using ByteString.induction_on with
  | h0 => simp [spaceRun_empty, leadSpaces]
  | hs b rest ih =>
      by_cases hb : IsSpaceB b = true
      · have h1 : spaceRun (b +: rest) = spaceRun rest + 1 := by
          simp [spaceRun_cons, hb]
        have h2 : leadSpaces (b :: rest.toList) = leadSpaces rest.toList + 1 := by
          simp [leadSpaces, hb]
        rw [ByteString.toList_cons, h1, h2, ih]
      · have h1 : spaceRun (b +: rest) = 0 := by
          simp [spaceRun_cons, hb]
        have h2 : leadSpaces (b :: rest.toList) = 0 := by
          simp [leadSpaces, hb]
        rw [ByteString.toList_cons, h1, h2]

theorem skipFrom_zero_eq (bs : Bytes) : skipFrom bs 0 = leadSpaces bs.toList := by
  rw [skipFrom_def, ByteString.drop_zero, Nat.zero_add, spaceRun_eq_leadSpaces]

/-- A whitespace-filled suffix has its whole length as its run. -/
theorem spaceRun_eq_length_of_all (bs : Bytes) :
    (∀ (k : Nat) (b : UInt8), bs[k]? = some b → IsSpaceB b = true) →
    spaceRun bs = bs.length := by
  induction bs using ByteString.induction_on with
  | h0 => intro _; rw [spaceRun_empty, ByteString.length_empty]
  | hs b rest ih =>
      intro h
      have hb : IsSpaceB b = true := h 0 b (by rw [ByteString.getElem?_cons_zero])
      have hrest : ∀ (k : Nat) (b' : UInt8), rest[k]? = some b' → IsSpaceB b' = true := by
        intro k b' hk
        exact h (k + 1) b' (by rw [ByteString.getElem?_cons_succ]; exact hk)
      have h1 : spaceRun (b +: rest) = spaceRun rest + 1 := by
        simp [spaceRun_cons, hb]
      rw [h1, ih hrest, ByteString.length_cons]

/-- A non-whitespace byte at index zero leaves no run. -/
theorem spaceRun_eq_zero_of_getElem_zero {bs : Bytes} {b : UInt8}
    (h0 : bs[0]? = some b) (hb : IsSpaceB b = false) : spaceRun bs = 0 := by
  rcases ByteString.eq_empty_or_cons bs with rfl | ⟨b', rest, rfl⟩
  · rw [ByteString.getElem?_empty] at h0
    exact absurd h0 (by simp)
  · rw [ByteString.getElem?_cons_zero] at h0
    injection h0 with hb'
    rw [← hb'] at hb
    rw [spaceRun_cons]
    simp [hb]

/-- A non-whitespace byte at the skip position is where the skip stops. -/
theorem skipFrom_of_getElem_nonspace {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) (hb : IsSpaceB b = false) : skipFrom bs i = i := by
  have h0 : (bs.drop i)[0]? = some b := by
    rw [ByteString.getElem?_drop, Nat.add_zero]
    exact h
  rw [skipFrom_def, spaceRun_eq_zero_of_getElem_zero h0 hb, Nat.add_zero]

/-! ## Reading bytes back through `drop` -/

theorem getElem?_of_toList_drop {bs : Bytes} {i k : Nat} {b : UInt8} {l : List UInt8}
    (hl : (bs.drop i).toList = l) (hk : l[k]? = some b) : bs[i + k]? = some b := by
  rw [← ByteString.getElem?_drop bs i k,
    ← ByteString.toList_getElem?_eq_getElem? (bs.drop i) k, hl, hk]

theorem hasPrefix_of_toList_drop {bs : Bytes} {i : Nat} {l post : List UInt8}
    (h : (bs.drop i).toList = l ++ post) : HasPrefix bs i (literal l) := by
  unfold HasPrefix
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take, ByteString.toList_literal, ByteString.length_eq_size,
    ByteString.size_literal, h, List.take_left]

/-! ## The geometry of a nonempty trimmed form -/

/-- A document whose trimmed form is a nonempty list starting with a
non-whitespace byte splits into a whitespace prefix, the form, and a whitespace
tail; `skipFrom` starts at the form and ends at the document's end. -/
theorem form_geometry {bs : Bytes} {form : List UInt8} (hne : form ≠ [])
    (hhead : ∀ (b : UInt8) (t : List UInt8), form = b :: t → IsSpaceB b = false)
    (htrim : trimmed bs = form) :
    ∃ pre post, allSpace pre ∧ allSpace post ∧
      bs.toList = pre ++ form ++ post ∧
      skipFrom bs 0 = pre.length ∧
      (bs.drop (skipFrom bs 0)).toList = form ++ post ∧
      skipFrom bs (skipFrom bs 0 + form.length) = bs.length := by
  obtain ⟨pre, post, hpre, hpost, heq⟩ := trimmed_spec_all bs
  have heq' : bs.toList = pre ++ (form ++ post) := by
    rw [heq, show trimFront (trimBack bs.toList) = form from htrim, List.append_assoc]
  have hzero : leadSpaces (form ++ post) = 0 := by
    obtain ⟨b, t, hbt⟩ : ∃ b t, form = b :: t := by
      cases form with
      | nil => exact absurd rfl hne
      | cons b t => exact ⟨b, t, rfl⟩
    rw [hbt]
    exact leadSpaces_cons_of_nonspace (hhead b t hbt)
  have hskip0 : skipFrom bs 0 = pre.length := by
    have h1 : leadSpaces bs.toList = pre.length + leadSpaces (form ++ post) := by
      rw [heq', leadSpaces_append_of_allSpace hpre]
    rw [skipFrom_zero_eq, h1, hzero, Nat.add_zero]
  have hdrop1 : (bs.drop (skipFrom bs 0)).toList = form ++ post := by
    rw [ByteString.toList_drop, hskip0, heq']
    rw [List.drop_left]
  have hbllen : bs.length = pre.length + form.length + post.length := by
    have h2 := congrArg List.length heq'
    simp only [ByteString.toList_length, List.length_append] at h2
    rw [ByteString.length_eq_size]
    omega
  have hskipend : skipFrom bs (skipFrom bs 0 + form.length) = bs.length := by
    have hdrop2 : (bs.drop (skipFrom bs 0 + form.length)).toList = post := by
      rw [ByteString.toList_drop, heq', hskip0]
      rw [← List.drop_drop, List.drop_left, List.drop_left]
    have hall : ∀ (k : Nat) (b : UInt8),
        (bs.drop (skipFrom bs 0 + form.length))[k]? = some b → IsSpaceB b = true := by
      intro k b hk
      have hk' : (bs.drop (skipFrom bs 0 + form.length)).toList[k]? = some b := by
        rw [ByteString.toList_getElem?_eq_getElem?]
        exact hk
      rw [hdrop2] at hk'
      obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hk'
      exact hpost b (hval ▸ List.getElem_mem hlt)
    have hrun : spaceRun (bs.drop (skipFrom bs 0 + form.length)) =
        (bs.drop (skipFrom bs 0 + form.length)).length :=
      spaceRun_eq_length_of_all _ hall
    rw [skipFrom_def, hrun, ByteString.length_drop]
    omega
  exact ⟨pre, post, hpre, hpost, by rw [heq, show trimFront (trimBack bs.toList) = form from htrim],
    hskip0, hdrop1, hskipend⟩

/-! ## The six forms -/

theorem strictText_array_empty {bs : Bytes} (h : trimmed bs = [0x5B, 0x5D]) :
    StrictText bs (.array []) := by
  obtain ⟨pre, post, hpre, hpost, heq, hi, hdrop1, hskip⟩ :=
    form_geometry (form := [0x5B, 0x5D]) (by simp)
      (by
        intro b t hbt
        injection hbt with hb _
        rw [← hb]
        decide) h
  have hl : bs[skipFrom bs 0]? = some 0x5B :=
    getElem?_of_toList_drop (k := 0) hdrop1 (by simp)
  have hr : bs[skipFrom bs 0 + 1]? = some 0x5D :=
    getElem?_of_toList_drop (k := 1) hdrop1 (by simp)
  have hskip1 : skipFrom bs (skipFrom bs 0 + 1) = skipFrom bs 0 + 1 :=
    skipFrom_of_getElem_nonspace hr (by decide)
  have hb : ArrBody .strict bs (skipFrom bs (skipFrom bs 0 + 1)) [] (skipFrom bs 0 + 1) := by
    rw [hskip1]
    exact ArrBody.empty hr
  have hv : ValueAt .strict bs (skipFrom bs 0) (.array []) (skipFrom bs 0 + 1 + 1) :=
    ValueAt.array hl hb hr
  exact ⟨skipFrom bs 0, skipFrom bs 0 + 2, rfl, hv, hskip⟩

theorem strictText_object_empty {bs : Bytes} (h : trimmed bs = [0x7B, 0x7D]) :
    StrictText bs (.object []) := by
  obtain ⟨pre, post, hpre, hpost, heq, hi, hdrop1, hskip⟩ :=
    form_geometry (form := [0x7B, 0x7D]) (by simp)
      (by
        intro b t hbt
        injection hbt with hb _
        rw [← hb]
        decide) h
  have hl : bs[skipFrom bs 0]? = some 0x7B :=
    getElem?_of_toList_drop (k := 0) hdrop1 (by simp)
  have hr : bs[skipFrom bs 0 + 1]? = some 0x7D :=
    getElem?_of_toList_drop (k := 1) hdrop1 (by simp)
  have hskip1 : skipFrom bs (skipFrom bs 0 + 1) = skipFrom bs 0 + 1 :=
    skipFrom_of_getElem_nonspace hr (by decide)
  have hb : ObjBody .strict bs (skipFrom bs (skipFrom bs 0 + 1)) [] (skipFrom bs 0 + 1) := by
    rw [hskip1]
    exact ObjBody.empty hr
  have hv : ValueAt .strict bs (skipFrom bs 0) (.object []) (skipFrom bs 0 + 1 + 1) :=
    ValueAt.object hl hb hr
  exact ⟨skipFrom bs 0, skipFrom bs 0 + 2, rfl, hv, hskip⟩

theorem strictText_string_empty {bs : Bytes} (h : trimmed bs = [0x22, 0x22]) :
    StrictText bs (.string []) := by
  obtain ⟨pre, post, hpre, hpost, heq, hi, hdrop1, hskip⟩ :=
    form_geometry (form := [0x22, 0x22]) (by simp)
      (by
        intro b t hbt
        injection hbt with hb _
        rw [← hb]
        decide) h
  have hq : bs[skipFrom bs 0]? = some 0x22 :=
    getElem?_of_toList_drop (k := 0) hdrop1 (by simp)
  have hq2 : bs[skipFrom bs 0 + 1]? = some 0x22 :=
    getElem?_of_toList_drop (k := 1) hdrop1 (by simp)
  have hcons : bs.drop (skipFrom bs 0 + 1) =
      0x22 +: bs.drop (skipFrom bs 0 + 1 + 1) :=
    ByteString.drop_eq_getElem_cons hq2
  have hs : StringAt .strict bs (skipFrom bs 0) (skipFrom bs 0 + 2) [] := by
    refine ⟨hq, bs.drop (skipFrom bs 0 + 2), ?_, ?_⟩
    · rw [hcons]
      exact StrChars.nil
    · rfl
  have hv : ValueAt .strict bs (skipFrom bs 0) (.string []) (skipFrom bs 0 + 2) :=
    ValueAt.string hs
  exact ⟨skipFrom bs 0, skipFrom bs 0 + 2, rfl, hv, hskip⟩

theorem strictText_true {bs : Bytes} (h : trimmed bs = [0x74, 0x72, 0x75, 0x65]) :
    StrictText bs (.bool true) := by
  obtain ⟨pre, post, hpre, hpost, heq, hi, hdrop1, hskip⟩ :=
    form_geometry (form := [0x74, 0x72, 0x75, 0x65]) (by simp)
      (by
        intro b t hbt
        injection hbt with hb _
        rw [← hb]
        decide) h
  have hp : HasPrefix bs (skipFrom bs 0) (literal [0x74, 0x72, 0x75, 0x65]) :=
    hasPrefix_of_toList_drop hdrop1
  have hv : ValueAt .strict bs (skipFrom bs 0) (.bool true) (skipFrom bs 0 + 4) :=
    ValueAt.true hp
  exact ⟨skipFrom bs 0, skipFrom bs 0 + 4, rfl, hv, hskip⟩

theorem strictText_false {bs : Bytes} (h : trimmed bs = [0x66, 0x61, 0x6C, 0x73, 0x65]) :
    StrictText bs (.bool false) := by
  obtain ⟨pre, post, hpre, hpost, heq, hi, hdrop1, hskip⟩ :=
    form_geometry (form := [0x66, 0x61, 0x6C, 0x73, 0x65]) (by simp)
      (by
        intro b t hbt
        injection hbt with hb _
        rw [← hb]
        decide) h
  have hp : HasPrefix bs (skipFrom bs 0) (literal [0x66, 0x61, 0x6C, 0x73, 0x65]) :=
    hasPrefix_of_toList_drop hdrop1
  have hv : ValueAt .strict bs (skipFrom bs 0) (.bool false) (skipFrom bs 0 + 5) :=
    ValueAt.false hp
  exact ⟨skipFrom bs 0, skipFrom bs 0 + 5, rfl, hv, hskip⟩

theorem strictText_null {bs : Bytes} (h : trimmed bs = [0x6E, 0x75, 0x6C, 0x6C]) :
    StrictText bs (.null) := by
  obtain ⟨pre, post, hpre, hpost, heq, hi, hdrop1, hskip⟩ :=
    form_geometry (form := [0x6E, 0x75, 0x6C, 0x6C]) (by simp)
      (by
        intro b t hbt
        injection hbt with hb _
        rw [← hb]
        decide) h
  have hp : HasPrefix bs (skipFrom bs 0) (literal [0x6E, 0x75, 0x6C, 0x6C]) :=
    hasPrefix_of_toList_drop hdrop1
  have hv : ValueAt .strict bs (skipFrom bs 0) (.null) (skipFrom bs 0 + 4) :=
    ValueAt.null hp
  exact ⟨skipFrom bs 0, skipFrom bs 0 + 4, rfl, hv, hskip⟩

/-! ## The pre-scan's answers -/

/-- The prescan's six possible values, in the order its branches test them. -/
theorem exactForm_values (bs : Bytes) (v : Value) (h : exactForm bs = some v) :
    v = .array [] ∨ v = .object [] ∨ v = .string [] ∨ v = .bool true ∨
      v = .bool false ∨ v = .null := by
  unfold exactForm at h
  split at h
  · split at h
    case h_1 =>
      simp only [Option.some.injEq] at h
      exact Or.inl h.symm
    case h_2 =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inl h.symm)
    case h_3 =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inl h.symm))
    case h_4 =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
    case h_5 =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
    case h_6 =>
      simp only [Option.some.injEq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))
    case h_7 => simp at h
  · simp at h

/-- Every value the prescan returns has nesting depth at most one. -/
theorem exactForm_depth (bs : Bytes) (v : Value) (h : exactForm bs = some v) :
    Value.depth v ≤ maxDepth := by
  rcases exactForm_values bs v h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A document longer than the bound is not an exact form. -/
theorem exactForm_bounded (bs : Bytes) (h : tinyBound < bs.length) : exactForm bs = none := by
  unfold exactForm
  rw [if_neg (by omega)]

/-- The prescan is sound: everything it answers, the single pass accepts. -/
theorem exactForm_sound_of (hc : FusedComplete) : ExactSound := by
  intro bs v h
  have hs : StrictText bs v := by
    unfold exactForm at h
    split at h
    · split at h
      case h_1 =>
        simp only [Option.some.injEq] at h
        rw [← h]
        exact strictText_array_empty (by assumption)
      case h_2 =>
        simp only [Option.some.injEq] at h
        rw [← h]
        exact strictText_object_empty (by assumption)
      case h_3 =>
        simp only [Option.some.injEq] at h
        rw [← h]
        exact strictText_string_empty (by assumption)
      case h_4 =>
        simp only [Option.some.injEq] at h
        rw [← h]
        exact strictText_true (by assumption)
      case h_5 =>
        simp only [Option.some.injEq] at h
        rw [← h]
        exact strictText_false (by assumption)
      case h_6 =>
        simp only [Option.some.injEq] at h
        rw [← h]
        exact strictText_null (by assumption)
      case h_7 => simp at h
    · simp at h
  exact hc bs v hs (exactForm_depth bs v h)

/-- The prescan's answers, in one statement: the six forms and their values. -/
theorem exactForm_none_iff (bs : Bytes) :
    exactForm bs = none ↔
      ¬ (bs.length ≤ tinyBound ∧
        (trimmed bs = [0x5B, 0x5D] ∨ trimmed bs = [0x7B, 0x7D] ∨
          trimmed bs = [0x22, 0x22] ∨ trimmed bs = [0x74, 0x72, 0x75, 0x65] ∨
          trimmed bs = [0x66, 0x61, 0x6C, 0x73, 0x65] ∨
          trimmed bs = [0x6E, 0x75, 0x6C, 0x6C])) := by
  constructor
  · intro h
    rintro ⟨hlen, hforms⟩
    unfold exactForm at h
    rw [if_pos hlen] at h
    rcases hforms with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] at h <;> simp at h
  · intro h
    by_cases hlen : bs.length ≤ tinyBound
    · unfold exactForm
      rw [if_pos hlen]
      by_cases hforms : trimmed bs = [0x5B, 0x5D] ∨ trimmed bs = [0x7B, 0x7D] ∨
          trimmed bs = [0x22, 0x22] ∨ trimmed bs = [0x74, 0x72, 0x75, 0x65] ∨
          trimmed bs = [0x66, 0x61, 0x6C, 0x73, 0x65] ∨
          trimmed bs = [0x6E, 0x75, 0x6C, 0x6C]
      · exact absurd ⟨hlen, hforms⟩ h
      · split
        all_goals
          (first
            | rfl
            | (exfalso; exact hforms (Or.inl (by assumption)))
            | (exfalso; exact hforms (Or.inr (Or.inl (by assumption))))
            | (exfalso; exact hforms (Or.inr (Or.inr (Or.inl (by assumption)))))
            | (exfalso; exact hforms (Or.inr (Or.inr (Or.inr (Or.inl (by assumption))))))
            | (exfalso; exact hforms (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))))
            | (exfalso; exact hforms (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by assumption))))))))
    · unfold exactForm
      rw [if_neg hlen]

/-! ## Concrete witnesses -/

theorem witness_array : exactForm (literal [0x5B, 0x5D]) = some (.array []) := by
  simp [exactForm, trimmed, trimFront, trimBack, ByteString.toList_literal, IsSpaceB, tinyBound]

theorem witness_array_spaced :
    exactForm (literal [0x20, 0x5B, 0x5D, 0x20]) = some (.array []) := by
  simp [exactForm, trimmed, trimFront, trimBack, ByteString.toList_literal, IsSpaceB, tinyBound]

theorem witness_string : exactForm (literal [0x22, 0x22]) = some (.string []) := by
  simp [exactForm, trimmed, trimFront, trimBack, ByteString.toList_literal, IsSpaceB, tinyBound]

theorem exact_witness_true : exactForm (literal [0x74, 0x72, 0x75, 0x65]) = some (.bool true) := by
  simp [exactForm, trimmed, trimFront, trimBack, ByteString.toList_literal, IsSpaceB, tinyBound]

theorem witness_false :
    exactForm (literal [0x66, 0x61, 0x6C, 0x73, 0x65]) = some (.bool false) := by
  simp [exactForm, trimmed, trimFront, trimBack, ByteString.toList_literal, IsSpaceB, tinyBound]

theorem exact_witness_null : exactForm (literal [0x6E, 0x75, 0x6C, 0x6C]) = some (.null) := by
  simp [exactForm, trimmed, trimFront, trimBack, ByteString.toList_literal, IsSpaceB, tinyBound]

theorem witness_too_long :
    exactForm (literal (List.replicate 74 0x20 ++ [0x74, 0x72, 0x75, 0x65])) = none :=
  exactForm_bounded _ (by decide)

#print axioms exactForm_sound_of
#print axioms exactForm_values
#print axioms witness_too_long

end Zjson.ParserProof.ModelFused
