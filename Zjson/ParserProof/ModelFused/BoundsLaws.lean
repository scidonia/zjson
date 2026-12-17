/-
# The reference's own depth and token bounds

`decode` instantiates its limit with `maxDepth := bs.length`, so the two
reference bounds `validDocument_depth_le` and `validDocument_tokenCount_le`
state that a document accepted by RFC 8259's grammar is no deeper and no longer,
in tokens, than the bytes carrying it.

The proof measures each of the six grammar relations against its own span
`j - i`, in a `Prop` that also records the span is ordered (`i ≤ j`):

* a scalar's span is at least its lexeme's bytes,
* a container's span holds both brackets and every child's span plus one
  separator per child,
* an object member's span holds the key token, the colon and the value.

These are one induction over the `ValueAt` derivation, whose recursor carries
the other five relations' measure hypotheses as premises.
-/
import Zjson.ParserProof.ModelFused.Statements

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## Span facts for the two leaf productions -/

/-- A string literal occupies at least its two quotes: the body `StrChars`
consumes a nonempty prefix, so the closing quote lies at or after `i + 2`. -/
theorem stringAt_span_ge {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : i + 2 ≤ j := by
  obtain ⟨hq, rest, hchars, hdrop⟩ := h
  obtain ⟨pre, hpre⟩ := strChars_split hchars
  have hi : i < bs.length := by
    have := (ByteString.getElem?_eq_some_iff.mp hq).1
    simpa [ByteString.length_eq_size] using this
  have hrest : rest.length = bs.length - j := by
    rw [← hdrop]
    exact ByteString.length_drop bs j
  have hsplit : (bs.drop (i + 1)).length = pre.length + rest.length := by
    rw [hpre, ByteString.length_append]
  have hdrop_len : (bs.drop (i + 1)).length = bs.length - (i + 1) :=
    ByteString.length_drop bs (i + 1)
  have hpos : 0 < pre.length := by
    have := strChars_suffix_lt hchars
    omega
  omega

/-- A number lexeme is nonempty, so its span is nonempty. -/
theorem numberAt_span_pos {bs : Bytes} {i j : Nat} (h : NumberAt bs i j) : i < j := by
  obtain ⟨hij, hnum⟩ := h
  have hpos : 0 < ((bs.drop i).take (j - i)).length := rfcNumber_nonempty hnum
  rw [ByteString.length_take, ByteString.length_drop] at hpos
  have := (Nat.lt_min.mp hpos).1
  omega

/-! ## The six span measures -/

/-- A value's depth and token count fit its span. -/
def VB (i : Nat) (v : Value) (j : Nat) : Prop :=
  i ≤ j ∧ Value.depth v ≤ j - i ∧ Value.tokenCount v ≤ j - i

/-- An array body's elements fit its span, both brackets excluded: the array
value itself is `tokenCount`≤ span + 2. -/
def AB (i : Nat) (vs : List Value) (j : Nat) : Prop :=
  i ≤ j ∧ elemsDepth vs ≤ j - i ∧ Value.tokenCount (.array vs) ≤ (j - i) + 2

/-- An element list's depths fit its span, and its element count is at most the
span plus one: the closing bracket or the separator that follows the last
element is the extra byte. -/
def EB (i : Nat) (vs : List Value) (j : Nat) : Prop :=
  i ≤ j ∧ elemsDepth vs ≤ j - i ∧ elemsCount vs ≤ (j - i) + 1

/-- A member's value fits its span, and its token count plus the key token and
the colon fits the span. -/
def MB (i : Nat) (mem : List Nat × Value) (j : Nat) : Prop :=
  i ≤ j ∧ Value.depth mem.2 ≤ j - i ∧ Value.tokenCount mem.2 + 2 ≤ j - i

/-- A member list's depths fit its span, and its member count is at most the span
plus one. -/
def MsB (i : Nat) (ms : List (List Nat × Value)) (j : Nat) : Prop :=
  i ≤ j ∧ membersDepth ms ≤ j - i ∧ membersCount ms ≤ (j - i) + 1

/-- An object body's members fit its span: the object value itself is
`tokenCount`≤ span + 2. -/
def OB (i : Nat) (ms : List (List Nat × Value)) (j : Nat) : Prop :=
  i ≤ j ∧ membersDepth ms ≤ j - i ∧ Value.tokenCount (.object ms) ≤ (j - i) + 2

/-! ## The sixteen premise cases -/

theorem m_value_null {bs : Bytes} {i : Nat}
    (h : HasPrefix bs i (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C])) :
    VB i .null (i + 4) := by
  refine ⟨by omega, ?_, ?_⟩
  · show 0 ≤ (i + 4) - i
    omega
  · show 1 ≤ (i + 4) - i
    omega

theorem m_value_true {bs : Bytes} {i : Nat}
    (h : HasPrefix bs i (ByteString.literal [0x74, 0x72, 0x75, 0x65])) :
    VB i (.bool true) (i + 4) := by
  refine ⟨by omega, ?_, ?_⟩
  · show 0 ≤ (i + 4) - i
    omega
  · show 1 ≤ (i + 4) - i
    omega

theorem m_value_false {bs : Bytes} {i : Nat}
    (h : HasPrefix bs i (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65])) :
    VB i (.bool false) (i + 5) := by
  refine ⟨by omega, ?_, ?_⟩
  · show 0 ≤ (i + 5) - i
    omega
  · show 1 ≤ (i + 5) - i
    omega

theorem m_value_number {bs : Bytes} {i j : Nat}
    (h : NumberAt bs i j) :
    VB i (.number ((bs.drop i).take (j - i))) j := by
  obtain ⟨hij, hnum⟩ := h
  have hpos : i < j := numberAt_span_pos ⟨hij, hnum⟩
  refine ⟨hij, ?_, ?_⟩
  · show 0 ≤ j - i
    omega
  · show 1 ≤ j - i
    omega

theorem m_value_string {m : Strictness} {bs : Bytes} {i j : Nat} {cs : List Nat}
    (h : StringAt m bs i j cs) : VB i (.string cs) j := by
  have hge : i + 2 ≤ j := stringAt_span_ge h
  refine ⟨by omega, ?_, ?_⟩
  · show 0 ≤ j - i
    omega
  · show 1 ≤ j - i
    omega

theorem m_value_array {m : Strictness} {bs : Bytes} {i k : Nat} {vs : List Value}
    (hl : bs[i]? = some 0x5B) (hb : ArrBody m bs (skipFrom bs (i + 1)) vs k)
    (hr : bs[k]? = some 0x5D) (ih : AB (skipFrom bs (i + 1)) vs k) :
    VB i (.array vs) (k + 1) := by
  obtain ⟨hpk, hd, ht⟩ := ih
  have hpge : i + 1 ≤ skipFrom bs (i + 1) := skipFrom_ge bs (i + 1)
  refine ⟨by omega, ?_, ?_⟩
  · show 1 + elemsDepth vs ≤ (k + 1) - i
    omega
  · show Value.tokenCount (.array vs) ≤ (k + 1) - i
    omega

theorem m_value_object {m : Strictness} {bs : Bytes} {i k : Nat}
    {ms : List (List Nat × Value)}
    (hl : bs[i]? = some 0x7B) (hb : ObjBody m bs (skipFrom bs (i + 1)) ms k)
    (hr : bs[k]? = some 0x7D) (ih : OB (skipFrom bs (i + 1)) ms k) :
    VB i (.object ms) (k + 1) := by
  obtain ⟨hpk, hd, ht⟩ := ih
  have hpge : i + 1 ≤ skipFrom bs (i + 1) := skipFrom_ge bs (i + 1)
  refine ⟨by omega, ?_, ?_⟩
  · show 1 + membersDepth ms ≤ (k + 1) - i
    omega
  · show Value.tokenCount (.object ms) ≤ (k + 1) - i
    omega

theorem m_arr_empty {bs : Bytes} {i : Nat}
    (h : bs[i]? = some 0x5D) : AB i [] i := by
  refine ⟨by omega, ?_, ?_⟩
  · show elemsDepth [] ≤ i - i
    show 0 ≤ i - i
    omega
  · show Value.tokenCount (.array []) ≤ (i - i) + 2
    show 2 ≤ (i - i) + 2
    omega

theorem m_arr_elems {m : Strictness} {bs : Bytes} {i k : Nat} {vs : List Value}
    (he : Elems m bs i vs k) (h : bs[k]? = some 0x5D) (ih : EB i vs k) :
    AB i vs k := by
  obtain ⟨hik, hd, hc⟩ := ih
  refine ⟨hik, hd, ?_⟩
  cases vs with
  | nil =>
      show Value.tokenCount (.array []) ≤ (k - i) + 2
      show 2 ≤ (k - i) + 2
      omega
  | cons v vs' =>
      show Value.tokenCount (.array (v :: vs')) ≤ (k - i) + 2
      simp only [Value.tokenCount, elemsCount] at hc ⊢
      omega

theorem m_elems_last {m : Strictness} {bs : Bytes} {i j k : Nat} {v : Value}
    (hv : ValueAt m bs i v j) (hw : SpaceAt bs j k) (ih : VB i v j) :
    EB i [v] k := by
  obtain ⟨hij, hd, ht⟩ := ih
  have hjk : j ≤ k := hw.1
  refine ⟨by omega, ?_, ?_⟩
  · show max (Value.depth v) (elemsDepth []) ≤ k - i
    simp only [elemsDepth]
    omega
  · show Value.tokenCount v + 1 + elemsCount [] ≤ (k - i) + 1
    simp only [elemsCount]
    omega

theorem m_elems_cons {m : Strictness} {bs : Bytes} {i j1 j2 j3 j4 : Nat}
    {v : Value} {vs : List Value}
    (hv : ValueAt m bs i v j1) (hw1 : SpaceAt bs j1 j2) (hc : bs[j2]? = some 0x2C)
    (hw2 : SpaceAt bs (j2 + 1) j3) (hr : Elems m bs j3 vs j4)
    (ihv : VB i v j1) (ihr : EB j3 vs j4) :
    EB i (v :: vs) j4 := by
  obtain ⟨hi1, hd1, ht1⟩ := ihv
  obtain ⟨hi3, hd3, ht3⟩ := ihr
  have h12 : j1 ≤ j2 := hw1.1
  have h23 : j2 + 1 ≤ j3 := hw2.1
  refine ⟨by omega, ?_, ?_⟩
  · show max (Value.depth v) (elemsDepth vs) ≤ j4 - i
    omega
  · show Value.tokenCount v + 1 + elemsCount vs ≤ (j4 - i) + 1
    omega

theorem m_member_mk {m : Strictness} {bs : Bytes} {i j1 j2 j3 j4 : Nat}
    {cs : List Nat} {v : Value}
    (hk : StringAt m bs i j1 cs) (hw1 : SpaceAt bs j1 j2)
    (hc : bs[j2]? = some 0x3A) (hw2 : SpaceAt bs (j2 + 1) j3)
    (hv : ValueAt m bs j3 v j4) (ihv : VB j3 v j4) :
    MB i (cs, v) j4 := by
  obtain ⟨hi3, hd3, ht3⟩ := ihv
  have hs : i + 2 ≤ j1 := stringAt_span_ge hk
  have h12 : j1 ≤ j2 := hw1.1
  have h23 : j2 + 1 ≤ j3 := hw2.1
  refine ⟨by omega, ?_, ?_⟩
  · show Value.depth v ≤ j4 - i
    omega
  · show Value.tokenCount v + 2 ≤ j4 - i
    omega

theorem m_members_last {m : Strictness} {bs : Bytes} {i j k : Nat}
    {mem : List Nat × Value}
    (hm : Member m bs i mem j) (hw : SpaceAt bs j k) (ihm : MB i mem j) :
    MsB i [mem] k := by
  have hjk : j ≤ k := hw.1
  obtain ⟨hij, hd, ht⟩ := ihm
  refine ⟨by omega, ?_, ?_⟩
  · show max (Value.depth mem.2) (membersDepth []) ≤ k - i
    simp only [membersDepth]
    omega
  · show Value.tokenCount mem.2 + 3 + membersCount [] ≤ (k - i) + 1
    simp only [membersCount]
    omega

theorem m_members_cons {m : Strictness} {bs : Bytes} {i j1 j2 j3 j4 : Nat}
    {mem : List Nat × Value} {ms : List (List Nat × Value)}
    (hm : Member m bs i mem j1) (hw1 : SpaceAt bs j1 j2)
    (hc : bs[j2]? = some 0x2C) (hw2 : SpaceAt bs (j2 + 1) j3)
    (hr : Members m bs j3 ms j4)
    (ihm : MB i mem j1) (ihr : MsB j3 ms j4) :
    MsB i (mem :: ms) j4 := by
  have h12 : j1 ≤ j2 := hw1.1
  have h23 : j2 + 1 ≤ j3 := hw2.1
  obtain ⟨hi1, hd1, ht1⟩ := ihm
  obtain ⟨hi3, hd3, ht3⟩ := ihr
  refine ⟨by omega, ?_, ?_⟩
  · show max (Value.depth mem.2) (membersDepth ms) ≤ j4 - i
    omega
  · show Value.tokenCount mem.2 + 3 + membersCount ms ≤ (j4 - i) + 1
    omega

theorem m_obj_empty {bs : Bytes} {i : Nat}
    (h : bs[i]? = some 0x7D) : OB i [] i := by
  refine ⟨by omega, ?_, ?_⟩
  · show membersDepth [] ≤ i - i
    show 0 ≤ i - i
    omega
  · show Value.tokenCount (.object []) ≤ (i - i) + 2
    show 2 ≤ (i - i) + 2
    omega

theorem m_obj_members {m : Strictness} {bs : Bytes} {i k : Nat}
    {ms : List (List Nat × Value)}
    (hm : Members m bs i ms k) (h : bs[k]? = some 0x7D) (ihm : MsB i ms k) :
    OB i ms k := by
  obtain ⟨hik, hd, hc⟩ := ihm
  refine ⟨hik, hd, ?_⟩
  cases ms with
  | nil =>
      show Value.tokenCount (.object []) ≤ (k - i) + 2
      show 2 ≤ (k - i) + 2
      omega
  | cons mem ms' =>
      rcases mem with ⟨cs, v⟩
      show Value.tokenCount (.object ((cs, v) :: ms')) ≤ (k - i) + 2
      simp only [Value.tokenCount, membersCount] at hc ⊢
      omega

/-! ## The value bound, by the grammar's own recursor -/

/-- Every `ValueAt` derivation fits its span: the induction is the recursion the
six mutually defined relations come with, so a child derivation's measure is a
premise of its parent's case. -/
theorem valueAt_bounds {m : Strictness} {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (h : ValueAt m bs i v j) : VB i v j :=
  @ValueAt.rec m bs
    (fun i v j _ => VB i v j)
    (fun i vs j _ => AB i vs j)
    (fun i vs j _ => EB i vs j)
    (fun i mem j _ => MB i mem j)
    (fun i ms j _ => MsB i ms j)
    (fun i ms j _ => OB i ms j)
    m_value_null m_value_true m_value_false m_value_number m_value_string
    m_value_array m_value_object
    m_arr_empty m_arr_elems m_elems_last m_elems_cons
    m_member_mk m_members_last m_members_cons
    m_obj_empty m_obj_members
    i v j h

theorem valueAt_depth_le {m : Strictness} {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (h : ValueAt m bs i v j) : Value.depth v ≤ j - i :=
  (valueAt_bounds h).2.1

theorem valueAt_tokenCount_le {m : Strictness} {bs : Bytes} {i : Nat} {v : Value} {j : Nat}
    (h : ValueAt m bs i v j) : Value.tokenCount v ≤ j - i :=
  (valueAt_bounds h).2.2

/-! ## The reference's two bounds -/

theorem validDocument_depth_le_holds : validDocument_depth_le := by
  intro bs v hvd
  obtain ⟨⟨i, j, _h0, hv, hlen⟩, _hp⟩ := hvd
  have hb := valueAt_depth_le hv
  have hj : j ≤ bs.length := by
    rw [← hlen]
    exact skipFrom_ge bs j
  omega

theorem validDocument_tokenCount_le_holds : validDocument_tokenCount_le := by
  intro bs v hvd
  obtain ⟨⟨i, j, _h0, hv, hlen⟩, _hp⟩ := hvd
  have hb := valueAt_tokenCount_le hv
  have hj : j ≤ bs.length := by
    rw [← hlen]
    exact skipFrom_ge bs j
  omega

/-! ## Concrete witnesses

Each witness is a document the grammar derives, beside the two measures of its
value and the length of its bytes.  The number and the empty array are tight
(`tokenCount = length`); the nested array is tight in both measures (`depth` and
`tokenCount` equal its six bytes). -/

theorem spaceAt_self (bs : Bytes) (i : Nat) : SpaceAt bs i i := by
  refine ⟨by omega, ?_⟩
  intro k b h1 h2 _
  omega

private def dEmpty : Bytes := ByteString.literal [0x5B, 0x5D]
private def dNested : Bytes := ByteString.literal [0x5B, 0x5B, 0x5B, 0x5D, 0x5D, 0x5D]
private def dObject : Bytes := ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]
private def dEscaped : Bytes := ByteString.literal [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]
private def dOne : Bytes := ByteString.literal [0x31]

theorem w_empty_valid : ValidDocument dEmpty (.array []) := by
  refine ⟨⟨0, 2, by decide +kernel, ?_, by decide +kernel⟩, ?_⟩
  · refine ValueAt.array (hl := by decide +kernel) ?_ (hr := by decide +kernel)
    rw [show skipFrom dEmpty 1 = 1 from by decide +kernel]
    exact ArrBody.empty (by decide +kernel)
  · simp [Policy, Value.charPolicy]

theorem w_nested_valid : ValidDocument dNested (.array [.array [.array []]]) := by
  refine ⟨⟨0, 6, by decide +kernel, ?_, by decide +kernel⟩, ?_⟩
  · refine ValueAt.array (hl := by decide +kernel) ?_ (hr := by decide +kernel)
    show ArrBody .rfc dNested (skipFrom dNested 1) [.array [.array []]] 5
    rw [show skipFrom dNested 1 = 1 from by decide +kernel]
    refine ArrBody.elems ?_ (by decide +kernel)
    refine Elems.last ?_ (spaceAt_self dNested 5)
    show ValueAt .rfc dNested 1 (.array [.array []]) 5
    refine ValueAt.array (hl := by decide +kernel) ?_ (hr := by decide +kernel)
    show ArrBody .rfc dNested (skipFrom dNested 2) [.array []] 4
    rw [show skipFrom dNested 2 = 2 from by decide +kernel]
    refine ArrBody.elems ?_ (by decide +kernel)
    refine Elems.last ?_ (spaceAt_self dNested 4)
    show ValueAt .rfc dNested 2 (.array []) 4
    refine ValueAt.array (hl := by decide +kernel) ?_ (hr := by decide +kernel)
    show ArrBody .rfc dNested (skipFrom dNested 3) [] 3
    rw [show skipFrom dNested 3 = 3 from by decide +kernel]
    exact ArrBody.empty (by decide +kernel)
  · simp [Policy, charPolicy_array]

theorem w_object_valid :
    ValidDocument dObject (.object [([0x61], .number (ByteString.literal [0x31]))]) := by
  have hnd : (dObject.drop 5).take (6 - 5) = ByteString.literal [0x31] := by decide +kernel
  refine ⟨⟨0, 7, by decide +kernel, ?_, by decide +kernel⟩, ?_⟩
  · rw [← hnd]
    refine ValueAt.object (hl := by decide +kernel) ?_ (hr := by decide +kernel)
    show ObjBody .rfc dObject (skipFrom dObject 1)
      [([0x61], .number ((dObject.drop 5).take (6 - 5)))] 6
    rw [show skipFrom dObject 1 = 1 from by decide +kernel]
    refine ObjBody.members ?_ (by decide +kernel)
    refine Members.last ?_ (spaceAt_self dObject 6)
    refine Member.mk ?_ (spaceAt_self dObject 4) (by decide +kernel)
      (spaceAt_self dObject 5) ?_
    · refine ⟨by decide +kernel, dObject.drop 4, ?_, rfl⟩
      rw [show dObject.drop 2 =
        0x61 +: (0x22 +: (0x3A +: (0x31 +: (0x7D +: ByteString.empty))))
        from by decide +kernel]
      rw [show dObject.drop 4 =
        0x3A +: (0x31 +: (0x7D +: ByteString.empty)) from by decide +kernel]
      exact StrChars.cons
        (mid := 0x22 +: (0x3A +: (0x31 +: (0x7D +: ByteString.empty))))
        (StrChar.unescaped (Utf8Char.one (by decide)) (by decide) (by decide)
          (by decide) (by decide))
        StrChars.nil
    · refine ValueAt.number ?_
      refine ⟨by omega, ?_⟩
      rw [hnd]
      exact RfcNumber.pos (NumBody.plain
        (IntPart.lead (b := 0x31) (by decide) (by decide) Digits0.nil))
  · simp [Policy, charPolicy_object, membersPolicy_iff, List.mem_cons,
      Value.charPolicy]
    decide

theorem w_escaped_valid :
    ValidDocument dEscaped (.string [0x61, 0x0A, 0x62]) := by
  refine ⟨⟨0, 6, by decide +kernel, ?_, by decide +kernel⟩, ?_⟩
  · refine ValueAt.string ?_
    refine ⟨by decide +kernel, ByteString.empty, ?_, by decide +kernel⟩
    rw [show dEscaped.drop 1 =
      0x61 +: (0x5C +: (0x6E +: (0x62 +: (0x22 +: ByteString.empty))))
      from by decide +kernel]
    refine StrChars.cons
      (mid := 0x5C +: (0x6E +: (0x62 +: (0x22 +: ByteString.empty)))) ?_ ?_
    · exact StrChar.unescaped (Utf8Char.one (by decide)) (by decide) (by decide)
        (by decide) (by decide)
    · refine StrChars.cons (mid := 0x62 +: (0x22 +: ByteString.empty)) ?_ ?_
      · exact StrChar.short (e := 0x6E) (c := 0x0A) (by decide)
      · refine StrChars.cons (mid := 0x22 +: ByteString.empty) ?_ ?_
        · exact StrChar.unescaped (Utf8Char.one (by decide)) (by decide) (by decide)
            (by decide) (by decide)
        · exact StrChars.nil
  · simp [Policy, charPolicy_string, List.mem_cons]
    decide

theorem w_one_valid : ValidDocument dOne (.number (ByteString.literal [0x31])) := by
  have hdt : (dOne.drop 0).take (1 - 0) = ByteString.literal [0x31] := by decide +kernel
  refine ⟨⟨0, 1, by decide +kernel, ?_, by decide +kernel⟩, ?_⟩
  · rw [← hdt]
    refine ValueAt.number ?_
    refine ⟨by omega, ?_⟩
    rw [hdt]
    exact RfcNumber.pos (NumBody.plain
      (IntPart.lead (b := 0x31) (by decide) (by decide) Digits0.nil))
  · simp [Policy, charPolicy_number]

/-! ### The bounds at the witnesses -/

theorem w_empty_measures :
    Value.depth (.array []) = 1 ∧ Value.tokenCount (.array []) = 2 ∧
      dEmpty.length = 2 := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

theorem w_nested_measures :
    Value.depth (.array [.array [.array []]]) = 3 ∧
      Value.tokenCount (.array [.array [.array []]]) = 6 ∧ dNested.length = 6 := by
  refine ⟨rfl, rfl, ?_⟩
  decide +kernel

theorem w_nested_token_tight :
    Value.tokenCount (.array [.array [.array []]]) = dNested.length := by
  rw [w_nested_measures.2.1, w_nested_measures.2.2]

theorem w_nested_depth_bound :
    Value.depth (.array [.array [.array []]]) ≤ dNested.length := by
  rw [w_nested_measures.1, w_nested_measures.2.2]
  omega

theorem w_one_tight : Value.tokenCount (.number (ByteString.literal [0x31])) = dOne.length := by
  have h : dOne.length = 1 := by decide +kernel
  rw [h]
  rfl

theorem w_empty_depth_bound :
    Value.depth (.array []) ≤ dEmpty.length :=
  validDocument_depth_le_holds _ _ w_empty_valid

theorem w_nested_token_bound :
    Value.tokenCount (.array [.array [.array []]]) ≤ dNested.length :=
  validDocument_tokenCount_le_holds _ _ w_nested_valid

end Zjson.ParserProof.ModelFused

#print axioms Zjson.ParserProof.ModelFused.validDocument_depth_le_holds
#print axioms Zjson.ParserProof.ModelFused.validDocument_tokenCount_le_holds
#print axioms Zjson.ParserProof.ModelFused.valueAt_bounds
#print axioms Zjson.ParserProof.ModelFused.w_empty_valid
#print axioms Zjson.ParserProof.ModelFused.w_nested_valid
#print axioms Zjson.ParserProof.ModelFused.w_object_valid
#print axioms Zjson.ParserProof.ModelFused.w_escaped_valid
#print axioms Zjson.ParserProof.ModelFused.w_one_valid
#print axioms Zjson.ParserProof.ModelFused.w_nested_token_tight
#print axioms Zjson.ParserProof.ModelFused.w_one_tight
