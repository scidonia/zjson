/-
# UTF-8 and byte-scan laws of the fused model

The byte-scan contracts of `ModelFused.Statements`: the strict one-character
step, the whole-document strict-UTF-8 decision, the body decoder, and the body
policy scan.  The step contract carries a document-length conjunct: at a
multi-byte character that ends the document the `Utf8Char` conjunct alone held
for every `k` at or past the character's width, and the length bound is what
pins `k` to that width.

Each delivered law is followed by its `#print axioms` line, and the witnesses
give a concrete instance of each law.
-/
import Zjson.ParserProof.ModelFused.Statements

set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## Byte lookups through `drop` -/

/-- The byte at `i` when the suffix from `i` is a cons. -/
theorem getElem?_of_drop_cons {bs : Bytes} {i : Nat} {a : UInt8} {r : Bytes}
    (h : bs.drop i = a +: r) : bs[i]? = some a := by
  have h1 : bs.toList.drop i = a :: r.toList := by
    rw [← ByteString.toList_drop, h, ByteString.toList_cons]
  have h2 : bs.toList[i]? = some a := by
    have := congrArg (fun l : List UInt8 => l[0]?) h1
    rw [List.getElem?_drop] at this
    simpa using this
  rwa [ByteString.toList_getElem?_eq_getElem?] at h2

/-- The suffix from `i + 1` after peeling the byte at `i`. -/
theorem drop_one_cons {bs : Bytes} {i : Nat} {a : UInt8} {r : Bytes}
    (hd : bs.drop i = a +: r) : bs.drop (i + 1) = r := by
  rw [← ByteString.drop_drop (bs := bs) (i := 1) (j := i), hd]
  rw [show (1 : Nat) = 0 + 1 from rfl, ByteString.drop_succ_cons, ByteString.drop_zero]

/-- The suffix from `i + 2` after peeling two bytes. -/
theorem drop_two_cons {bs : Bytes} {i : Nat} {a b : UInt8} {r : Bytes}
    (hd : bs.drop i = a +: b +: r) : bs.drop (i + 2) = r := by
  rw [← ByteString.drop_drop (bs := bs) (i := 2) (j := i), hd]
  rw [show (2 : Nat) = 1 + 1 from rfl, ByteString.drop_succ_cons,
    show (1 : Nat) = 0 + 1 from rfl, ByteString.drop_succ_cons, ByteString.drop_zero]

/-- The suffix from `i + 3` after peeling three bytes. -/
theorem drop_three_cons {bs : Bytes} {i : Nat} {a b c : UInt8} {r : Bytes}
    (hd : bs.drop i = a +: b +: c +: r) : bs.drop (i + 3) = r := by
  rw [← ByteString.drop_drop (bs := bs) (i := 3) (j := i), hd]
  rw [show (3 : Nat) = 2 + 1 from rfl, ByteString.drop_succ_cons,
    show (2 : Nat) = 1 + 1 from rfl, ByteString.drop_succ_cons,
    show (1 : Nat) = 0 + 1 from rfl, ByteString.drop_succ_cons, ByteString.drop_zero]

/-- The suffix from `i + 4` after peeling four bytes. -/
theorem drop_four_cons {bs : Bytes} {i : Nat} {a b c d : UInt8} {r : Bytes}
    (hd : bs.drop i = a +: b +: c +: d +: r) : bs.drop (i + 4) = r := by
  rw [← ByteString.drop_drop (bs := bs) (i := 4) (j := i), hd]
  rw [show (4 : Nat) = 3 + 1 from rfl, ByteString.drop_succ_cons,
    show (3 : Nat) = 2 + 1 from rfl, ByteString.drop_succ_cons,
    show (2 : Nat) = 1 + 1 from rfl, ByteString.drop_succ_cons,
    show (1 : Nat) = 0 + 1 from rfl, ByteString.drop_succ_cons, ByteString.drop_zero]

@[simp] theorem drop_one_eq (a : UInt8) (r : Bytes) : (a +: r).drop 1 = r := by
  rw [show (1 : Nat) = 0 + 1 from rfl, ByteString.drop_succ_cons, ByteString.drop_zero]

@[simp] theorem drop_two_eq (a b : UInt8) (r : Bytes) : (a +: b +: r).drop 2 = r := by
  rw [show (2 : Nat) = 1 + 1 from rfl, ByteString.drop_succ_cons, drop_one_eq]

@[simp] theorem drop_three_eq (a b c : UInt8) (r : Bytes) : (a +: b +: c +: r).drop 3 = r := by
  rw [show (3 : Nat) = 2 + 1 from rfl, ByteString.drop_succ_cons, drop_two_eq]

@[simp] theorem drop_four_eq (a b c d : UInt8) (r : Bytes) : (a +: b +: c +: d +: r).drop 4 = r := by
  rw [show (4 : Nat) = 3 + 1 from rfl, ByteString.drop_succ_cons, drop_three_eq]

/-! ## The unit step, one branch per `Utf8Char` constructor -/

/-- The ASCII branch. -/
theorem utf8Step_one {bs : Bytes} {i stop : Nat} {b0 : UInt8}
    (hb : bs[i]? = some b0) (hlt : b0 < 0x80) (hi : i < stop) :
    utf8Step bs i stop = some (b0.toNat, 1) := by
  unfold utf8Step
  rw [dite_eq_left hi]
  simp only [hb]
  rw [ite_eq_left hlt]

/-- The two-byte branch. -/
theorem utf8Step_two {bs : Bytes} {i stop : Nat} {b0 b1 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: rest)
    (h0 : 0xC2 ≤ b0) (h0' : b0 ≤ 0xDF) (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF)
    (hc : c = (b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80))
    (hstop : i + 2 ≤ stop) :
    utf8Step bs i stop = some (c, 2) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide) h0
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1]
  rw [ite_eq_right hlt, ite_eq_left ⟨h0, h0'⟩, ite_eq_left ⟨h1, h1', hstop⟩]
  subst hc
  rfl

/-- The `E0` branch. -/
theorem utf8Step_three0 {bs : Bytes} {i stop : Nat} {b0 b1 b2 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: b2 +: rest)
    (h0 : 0xE0 ≤ b0) (he : b0 = 0xE0)
    (h1 : 0xA0 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (hc : c = (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
    (hstop : i + 3 ≤ stop) :
    utf8Step bs i stop = some (c, 3) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: b2 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hd2 : bs.drop (i + 2) = b2 +: rest := by
    have h := drop_two_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb2 : bs[i + 2]? = some b2 := getElem?_of_drop_cons hd2
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xE0) h0
  have hc2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1, hb2]
  rw [ite_eq_right hlt, ite_eq_right hc2, ite_eq_left he,
    ite_eq_left ⟨h1, h1', h2, h2', hstop⟩]
  subst hc
  rfl

/-- The `E1`..`EC` branch. -/
theorem utf8Step_three1 {bs : Bytes} {i stop : Nat} {b0 b1 b2 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: b2 +: rest)
    (h0 : 0xE1 ≤ b0) (h0' : b0 ≤ 0xEC)
    (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (hc : c = (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
    (hstop : i + 3 ≤ stop) :
    utf8Step bs i stop = some (c, 3) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: b2 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hd2 : bs.drop (i + 2) = b2 +: rest := by
    have h := drop_two_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb2 : bs[i + 2]? = some b2 := getElem?_of_drop_cons hd2
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide) h0
  have hc2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
    rintro ⟨ha, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hne : ¬ (b0 = 0xE0) := by
    intro he
    rw [he] at h0
    exact absurd h0 (by decide)
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1, hb2]
  rw [ite_eq_right hlt, ite_eq_right hc2, ite_eq_right hne,
    ite_eq_left ⟨h0, h0'⟩, ite_eq_left ⟨h1, h1', h2, h2', hstop⟩]
  subst hc
  rfl

/-- The `ED` branch. -/
theorem utf8Step_three2 {bs : Bytes} {i stop : Nat} {b0 b1 b2 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: b2 +: rest)
    (h0 : 0xED ≤ b0) (he : b0 = 0xED)
    (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0x9F) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (hc : c = 0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
    (hstop : i + 3 ≤ stop) :
    utf8Step bs i stop = some (c, 3) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: b2 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hd2 : bs.drop (i + 2) = b2 +: rest := by
    have h := drop_two_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb2 : bs[i + 2]? = some b2 := getElem?_of_drop_cons hd2
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xED) h0
  have hc2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneE0 : ¬ (b0 = 0xE0) := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hneEC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1, hb2]
  rw [ite_eq_right hlt, ite_eq_right hc2, ite_eq_right hneE0, ite_eq_right hneEC,
    ite_eq_left he, ite_eq_left ⟨h1, h1', h2, h2', hstop⟩]
  subst hc
  rfl

/-- The `EE`..`EF` branch. -/
theorem utf8Step_three3 {bs : Bytes} {i stop : Nat} {b0 b1 b2 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: b2 +: rest)
    (h0 : 0xEE ≤ b0) (h0' : b0 ≤ 0xEF)
    (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (hc : c = (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
    (hstop : i + 3 ≤ stop) :
    utf8Step bs i stop = some (c, 3) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: b2 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hd2 : bs.drop (i + 2) = b2 +: rest := by
    have h := drop_two_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb2 : bs[i + 2]? = some b2 := getElem?_of_drop_cons hd2
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide) h0
  have hc2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
    rintro ⟨ha, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneE0 : ¬ (b0 = 0xE0) := by
    intro he; rw [he] at h0; exact absurd h0 (by decide)
  have hneEC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
    rintro ⟨ha, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneED : ¬ (b0 = 0xED) := by
    intro he; rw [he] at h0; exact absurd h0 (by decide)
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1, hb2]
  rw [ite_eq_right hlt, ite_eq_right hc2, ite_eq_right hneE0, ite_eq_right hneEC,
    ite_eq_right hneED, ite_eq_left ⟨h0, h0'⟩, ite_eq_left ⟨h1, h1', h2, h2', hstop⟩]
  subst hc
  rfl

/-- The `F0` branch. -/
theorem utf8Step_four0 {bs : Bytes} {i stop : Nat} {b0 b1 b2 b3 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: rest)
    (h0 : 0xF0 ≤ b0) (he : b0 = 0xF0)
    (h1 : 0x90 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF)
    (hc : c = (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80))
    (hstop : i + 4 ≤ stop) :
    utf8Step bs i stop = some (c, 4) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hd2 : bs.drop (i + 2) = b2 +: b3 +: rest := by
    have h := drop_two_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb2 : bs[i + 2]? = some b2 := getElem?_of_drop_cons hd2
  have hd3 : bs.drop (i + 3) = b3 +: rest := by
    have h := drop_three_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb3 : bs[i + 3]? = some b3 := getElem?_of_drop_cons hd3
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xF0) h0
  have hc2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneE0 : ¬ (b0 = 0xE0) := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hneEC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneED : ¬ (b0 = 0xED) := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hneEE : ¬ (0xEE ≤ b0 ∧ b0 ≤ 0xEF) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1, hb2, hb3]
  rw [ite_eq_right hlt, ite_eq_right hc2, ite_eq_right hneE0, ite_eq_right hneEC,
    ite_eq_right hneED, ite_eq_right hneEE, ite_eq_left he,
    ite_eq_left ⟨h1, h1', h2, h2', h3, h3', hstop⟩]
  subst hc
  rfl

/-- The `F1`..`F3` branch. -/
theorem utf8Step_four1 {bs : Bytes} {i stop : Nat} {b0 b1 b2 b3 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: rest)
    (h0 : 0xF1 ≤ b0) (h0' : b0 ≤ 0xF3)
    (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0xBF) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF)
    (hc : c = (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80))
    (hstop : i + 4 ≤ stop) :
    utf8Step bs i stop = some (c, 4) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hd2 : bs.drop (i + 2) = b2 +: b3 +: rest := by
    have h := drop_two_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb2 : bs[i + 2]? = some b2 := getElem?_of_drop_cons hd2
  have hd3 : bs.drop (i + 3) = b3 +: rest := by
    have h := drop_three_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb3 : bs[i + 3]? = some b3 := getElem?_of_drop_cons hd3
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide) h0
  have hc2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
    rintro ⟨ha, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneE0 : ¬ (b0 = 0xE0) := by
    intro he; rw [he] at h0; exact absurd h0 (by decide)
  have hneEC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
    rintro ⟨ha, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneED : ¬ (b0 = 0xED) := by
    intro he; rw [he] at h0; exact absurd h0 (by decide)
  have hneEE : ¬ (0xEE ≤ b0 ∧ b0 ≤ 0xEF) := by
    rintro ⟨ha, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneF0 : ¬ (b0 = 0xF0) := by
    intro he; rw [he] at h0; exact absurd h0 (by decide)
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1, hb2, hb3]
  rw [ite_eq_right hlt, ite_eq_right hc2, ite_eq_right hneE0, ite_eq_right hneEC,
    ite_eq_right hneED, ite_eq_right hneEE, ite_eq_right hneF0,
    ite_eq_left ⟨h0, h0'⟩, ite_eq_left ⟨h1, h1', h2, h2', h3, h3', hstop⟩]
  subst hc
  rfl

/-- The `F4` branch. -/
theorem utf8Step_four2 {bs : Bytes} {i stop : Nat} {b0 b1 b2 b3 : UInt8} {rest : Bytes}
    {c : Nat}
    (hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: rest)
    (h0 : 0xF4 ≤ b0) (he : b0 = 0xF4)
    (h1 : 0x80 ≤ b1) (h1' : b1 ≤ 0x8F) (h2 : 0x80 ≤ b2) (h2' : b2 ≤ 0xBF)
    (h3 : 0x80 ≤ b3) (h3' : b3 ≤ 0xBF)
    (hc : c = 0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
      (b3.toNat - 0x80))
    (hstop : i + 4 ≤ stop) :
    utf8Step bs i stop = some (c, 4) := by
  have hb0 : bs[i]? = some b0 := getElem?_of_drop_cons hd
  have hd1 : bs.drop (i + 1) = b1 +: b2 +: b3 +: rest := by
    have h := drop_one_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb1 : bs[i + 1]? = some b1 := getElem?_of_drop_cons hd1
  have hd2 : bs.drop (i + 2) = b2 +: b3 +: rest := by
    have h := drop_two_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb2 : bs[i + 2]? = some b2 := getElem?_of_drop_cons hd2
  have hd3 : bs.drop (i + 3) = b3 +: rest := by
    have h := drop_three_cons (bs := bs) (i := i) hd
    simpa [hd] using h
  have hb3 : bs[i + 3]? = some b3 := getElem?_of_drop_cons hd3
  have hlt : ¬ (b0 < 0x80) := by
    rw [UInt8.not_lt]
    exact UInt8.le_trans (by decide : (0x80 : UInt8) ≤ 0xF4) h0
  have hc2 : ¬ (0xC2 ≤ b0 ∧ b0 ≤ 0xDF) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneE0 : ¬ (b0 = 0xE0) := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hneEC : ¬ (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneED : ¬ (b0 = 0xED) := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hneEE : ¬ (0xEE ≤ b0 ∧ b0 ≤ 0xEF) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  have hneF0 : ¬ (b0 = 0xF0) := by
    intro h; rw [h] at h0; exact absurd h0 (by decide)
  have hneF1 : ¬ (0xF1 ≤ b0 ∧ b0 ≤ 0xF3) := by
    rintro ⟨-, hb⟩
    exact absurd (UInt8.le_trans h0 hb) (by decide)
  unfold utf8Step
  rw [dite_eq_left (by omega)]
  simp only [hb0, hb1, hb2, hb3]
  rw [ite_eq_right hlt, ite_eq_right hc2, ite_eq_right hneE0, ite_eq_right hneEC,
    ite_eq_right hneED, ite_eq_right hneEE, ite_eq_right hneF0, ite_eq_right hneF1,
    ite_eq_left he, ite_eq_left ⟨h1, h1', h2, h2', h3, h3', hstop⟩]
  subst hc
  rfl

/-! ## The forward direction of the step contract

Every successful step reads its last byte from `bs`, which is the extra
conjunct the corrected contract carries. -/

/-- A successful lookup is in bounds. -/
theorem lt_length_of_getElem? {bs : Bytes} {i : Nat} {b : UInt8}
    (h : bs[i]? = some b) : i < bs.length :=
  (ByteString.getElem?_eq_some_iff.mp h).1

/-- A successful step yields the range bounds, the consumed character, and the
document-length bound. -/
theorem utf8Step_forward {bs : Bytes} {i stop c k : Nat}
    (h : utf8Step bs i stop = some (c, k)) :
    i + k ≤ stop ∧ k ≠ 0 ∧ Utf8Char (bs.drop i) c ((bs.drop i).drop k) ∧
      i + k ≤ bs.length := by
  by_cases hi : i < stop
  · unfold utf8Step at h
    rw [dite_eq_left hi] at h
    cases hq : bs[i]? with
    | none =>
        simp only [hq] at h
        simp at h
    | some b0 =>
        simp only [hq] at h
        by_cases hlt : b0 < 0x80
        · rw [ite_eq_left hlt] at h
          have hp : (b0.toNat, 1) = (c, k) := Option.some.inj h
          injection hp with hc hk
          subst hc; subst hk
          have hdr : (bs.drop i).drop 1 = bs.drop (i + 1) :=
            ByteString.drop_drop (bs := bs) (i := 1) (j := i)
          have hd : bs.drop i = b0 +: bs.drop (i + 1) :=
            ByteString.drop_eq_getElem_cons hq
          exact ⟨by omega, by omega, by rw [hdr, hd]; exact Utf8Char.one hlt,
            by have := lt_length_of_getElem? hq; omega⟩
        · rw [ite_eq_right hlt] at h
          by_cases hc2 : 0xC2 ≤ b0 ∧ b0 ≤ 0xDF
          · rw [ite_eq_left hc2] at h
            cases hq1 : bs[i + 1]? with
            | none =>
                simp only [hq1] at h
                simp at h
            | some b1 =>
                simp only [hq1] at h
                by_cases hcond : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ i + 2 ≤ stop
                · rw [ite_eq_left hcond] at h
                  obtain ⟨h1a, h1b, h1c⟩ := hcond
                  have hp : ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80), 2) = (c, k) :=
                    Option.some.inj h
                  injection hp with hc hk
                  subst hc; subst hk
                  have hdr : (bs.drop i).drop 2 = bs.drop (i + 2) :=
                    ByteString.drop_drop (bs := bs) (i := 2) (j := i)
                  have hd : bs.drop i = b0 +: b1 +: bs.drop (i + 2) := by
                    rw [ByteString.drop_eq_getElem_cons hq, ByteString.drop_eq_getElem_cons hq1]
                  exact ⟨by omega, by omega,
                    by rw [hdr, hd]; exact Utf8Char.two hc2.1 hc2.2 h1a h1b,
                    by have := lt_length_of_getElem? hq1; omega⟩
                · rw [ite_eq_right hcond] at h
                  simp at h
          · rw [ite_eq_right hc2] at h
            by_cases he0 : b0 = 0xE0
            · rw [ite_eq_left he0] at h
              cases hq1 : bs[i + 1]? with
              | none => simp only [hq1] at h; simp at h
              | some b1 =>
                  simp only [hq1] at h
                  cases hq2 : bs[i + 2]? with
                  | none => simp only [hq2] at h; simp at h
                  | some b2 =>
                      simp only [hq2] at h
                      by_cases hcond : 0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                          i + 3 ≤ stop
                      · rw [ite_eq_left hcond] at h
                        obtain ⟨h1a, h1b, h2a, h2b, hsc⟩ := hcond
                        have hp : ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80), 3) = (c, k) :=
                          Option.some.inj h
                        injection hp with hc hk
                        subst hc; subst hk
                        have hdr : (bs.drop i).drop 3 = bs.drop (i + 3) :=
                          ByteString.drop_drop (bs := bs) (i := 3) (j := i)
                        have hd : bs.drop i = b0 +: b1 +: b2 +: bs.drop (i + 3) := by
                          rw [ByteString.drop_eq_getElem_cons hq,
                            ByteString.drop_eq_getElem_cons hq1,
                            ByteString.drop_eq_getElem_cons hq2]
                        exact ⟨by omega, by omega,
                          by rw [hdr, hd, he0]; exact Utf8Char.three₀ h1a h1b h2a h2b,
                          by have := lt_length_of_getElem? hq2; omega⟩
                      · rw [ite_eq_right hcond] at h
                        simp at h
            · rw [ite_eq_right he0] at h
              by_cases hE1 : 0xE1 ≤ b0 ∧ b0 ≤ 0xEC
              · rw [ite_eq_left hE1] at h
                cases hq1 : bs[i + 1]? with
                | none => simp only [hq1] at h; simp at h
                | some b1 =>
                    simp only [hq1] at h
                    cases hq2 : bs[i + 2]? with
                    | none => simp only [hq2] at h; simp at h
                    | some b2 =>
                        simp only [hq2] at h
                        by_cases hcond : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                            i + 3 ≤ stop
                        · rw [ite_eq_left hcond] at h
                          obtain ⟨h1a, h1b, h2a, h2b, hsc⟩ := hcond
                          have hp : ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                              (b2.toNat - 0x80), 3) = (c, k) := Option.some.inj h
                          injection hp with hc hk
                          subst hc; subst hk
                          have hdr : (bs.drop i).drop 3 = bs.drop (i + 3) :=
                            ByteString.drop_drop (bs := bs) (i := 3) (j := i)
                          have hd : bs.drop i = b0 +: b1 +: b2 +: bs.drop (i + 3) := by
                            rw [ByteString.drop_eq_getElem_cons hq,
                              ByteString.drop_eq_getElem_cons hq1,
                              ByteString.drop_eq_getElem_cons hq2]
                          exact ⟨by omega, by omega,
                            by rw [hdr, hd]; exact Utf8Char.three₁ hE1.1 hE1.2 h1a h1b h2a h2b,
                            by have := lt_length_of_getElem? hq2; omega⟩
                        · rw [ite_eq_right hcond] at h
                          simp at h
              · rw [ite_eq_right hE1] at h
                by_cases heD : b0 = 0xED
                · rw [ite_eq_left heD] at h
                  cases hq1 : bs[i + 1]? with
                  | none => simp only [hq1] at h; simp at h
                  | some b1 =>
                      simp only [hq1] at h
                      cases hq2 : bs[i + 2]? with
                      | none => simp only [hq2] at h; simp at h
                      | some b2 =>
                          simp only [hq2] at h
                          by_cases hcond : 0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                              i + 3 ≤ stop
                          · rw [ite_eq_left hcond] at h
                            obtain ⟨h1a, h1b, h2a, h2b, hsc⟩ := hcond
                            have hp : (0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80),
                                3) = (c, k) := Option.some.inj h
                            injection hp with hc hk
                            subst hc; subst hk
                            have hdr : (bs.drop i).drop 3 = bs.drop (i + 3) :=
                              ByteString.drop_drop (bs := bs) (i := 3) (j := i)
                            have hd : bs.drop i = b0 +: b1 +: b2 +: bs.drop (i + 3) := by
                              rw [ByteString.drop_eq_getElem_cons hq,
                                ByteString.drop_eq_getElem_cons hq1,
                                ByteString.drop_eq_getElem_cons hq2]
                            exact ⟨by omega, by omega,
                              by rw [hdr, hd, heD]; exact Utf8Char.three₂ h1a h1b h2a h2b,
                              by have := lt_length_of_getElem? hq2; omega⟩
                          · rw [ite_eq_right hcond] at h
                            simp at h
                · rw [ite_eq_right heD] at h
                  by_cases hEE : 0xEE ≤ b0 ∧ b0 ≤ 0xEF
                  · rw [ite_eq_left hEE] at h
                    cases hq1 : bs[i + 1]? with
                    | none => simp only [hq1] at h; simp at h
                    | some b1 =>
                        simp only [hq1] at h
                        cases hq2 : bs[i + 2]? with
                        | none => simp only [hq2] at h; simp at h
                        | some b2 =>
                            simp only [hq2] at h
                            by_cases hcond : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                                i + 3 ≤ stop
                            · rw [ite_eq_left hcond] at h
                              obtain ⟨h1a, h1b, h2a, h2b, hsc⟩ := hcond
                              have hp : ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                                  (b2.toNat - 0x80), 3) = (c, k) := Option.some.inj h
                              injection hp with hc hk
                              subst hc; subst hk
                              have hdr : (bs.drop i).drop 3 = bs.drop (i + 3) :=
                                ByteString.drop_drop (bs := bs) (i := 3) (j := i)
                              have hd : bs.drop i = b0 +: b1 +: b2 +: bs.drop (i + 3) := by
                                rw [ByteString.drop_eq_getElem_cons hq,
                                  ByteString.drop_eq_getElem_cons hq1,
                                  ByteString.drop_eq_getElem_cons hq2]
                              exact ⟨by omega, by omega,
                                by rw [hdr, hd]; exact Utf8Char.three₃ hEE.1 hEE.2 h1a h1b h2a h2b,
                                by have := lt_length_of_getElem? hq2; omega⟩
                            · rw [ite_eq_right hcond] at h
                              simp at h
                  · rw [ite_eq_right hEE] at h
                    by_cases heF0 : b0 = 0xF0
                    · rw [ite_eq_left heF0] at h
                      cases hq1 : bs[i + 1]? with
                      | none => simp only [hq1] at h; simp at h
                      | some b1 =>
                          simp only [hq1] at h
                          cases hq2 : bs[i + 2]? with
                          | none => simp only [hq2] at h; simp at h
                          | some b2 =>
                              simp only [hq2] at h
                              cases hq3 : bs[i + 3]? with
                              | none => simp only [hq3] at h; simp at h
                              | some b3 =>
                                  simp only [hq3] at h
                                  by_cases hcond : 0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                                      0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧ i + 4 ≤ stop
                                  · rw [ite_eq_left hcond] at h
                                    obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b, hsc⟩ := hcond
                                    have hp : ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                                        (b3.toNat - 0x80), 4) = (c, k) := Option.some.inj h
                                    injection hp with hc hk
                                    subst hc; subst hk
                                    have hdr : (bs.drop i).drop 4 = bs.drop (i + 4) :=
                                      ByteString.drop_drop (bs := bs) (i := 4) (j := i)
                                    have hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: bs.drop (i + 4) := by
                                      rw [ByteString.drop_eq_getElem_cons hq,
                                        ByteString.drop_eq_getElem_cons hq1,
                                        ByteString.drop_eq_getElem_cons hq2,
                                        ByteString.drop_eq_getElem_cons hq3]
                                    exact ⟨by omega, by omega,
                                      by rw [hdr, hd, heF0]; exact Utf8Char.four₀ h1a h1b h2a h2b h3a h3b,
                                      by have := lt_length_of_getElem? hq3; omega⟩
                                  · rw [ite_eq_right hcond] at h
                                    simp at h
                    · rw [ite_eq_right heF0] at h
                      by_cases hF1 : 0xF1 ≤ b0 ∧ b0 ≤ 0xF3
                      · rw [ite_eq_left hF1] at h
                        cases hq1 : bs[i + 1]? with
                        | none => simp only [hq1] at h; simp at h
                        | some b1 =>
                            simp only [hq1] at h
                            cases hq2 : bs[i + 2]? with
                            | none => simp only [hq2] at h; simp at h
                            | some b2 =>
                                simp only [hq2] at h
                                cases hq3 : bs[i + 3]? with
                                | none => simp only [hq3] at h; simp at h
                                | some b3 =>
                                    simp only [hq3] at h
                                    by_cases hcond : 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                                        0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧ i + 4 ≤ stop
                                    · rw [ite_eq_left hcond] at h
                                      obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b, hsc⟩ := hcond
                                      have hp : ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                                          (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80), 4) = (c, k) :=
                                        Option.some.inj h
                                      injection hp with hc hk
                                      subst hc; subst hk
                                      have hdr : (bs.drop i).drop 4 = bs.drop (i + 4) :=
                                        ByteString.drop_drop (bs := bs) (i := 4) (j := i)
                                      have hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: bs.drop (i + 4) := by
                                        rw [ByteString.drop_eq_getElem_cons hq,
                                          ByteString.drop_eq_getElem_cons hq1,
                                          ByteString.drop_eq_getElem_cons hq2,
                                          ByteString.drop_eq_getElem_cons hq3]
                                      exact ⟨by omega, by omega,
                                        by rw [hdr, hd]; exact Utf8Char.four₁ hF1.1 hF1.2 h1a h1b h2a h2b h3a h3b,
                                        by have := lt_length_of_getElem? hq3; omega⟩
                                    · rw [ite_eq_right hcond] at h
                                      simp at h
                      · rw [ite_eq_right hF1] at h
                        by_cases heF4 : b0 = 0xF4
                        · rw [ite_eq_left heF4] at h
                          cases hq1 : bs[i + 1]? with
                          | none => simp only [hq1] at h; simp at h
                          | some b1 =>
                              simp only [hq1] at h
                              cases hq2 : bs[i + 2]? with
                              | none => simp only [hq2] at h; simp at h
                              | some b2 =>
                                  simp only [hq2] at h
                                  cases hq3 : bs[i + 3]? with
                                  | none => simp only [hq3] at h; simp at h
                                  | some b3 =>
                                      simp only [hq3] at h
                                      by_cases hcond : 0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                                          0x80 ≤ b3 ∧ b3 ≤ 0xBF ∧ i + 4 ≤ stop
                                      · rw [ite_eq_left hcond] at h
                                        obtain ⟨h1a, h1b, h2a, h2b, h3a, h3b, hsc⟩ := hcond
                                        have hp : (0x100000 + (b1.toNat - 0x80) * 0x1000 +
                                            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80), 4) = (c, k) :=
                                          Option.some.inj h
                                        injection hp with hc hk
                                        subst hc; subst hk
                                        have hdr : (bs.drop i).drop 4 = bs.drop (i + 4) :=
                                          ByteString.drop_drop (bs := bs) (i := 4) (j := i)
                                        have hd : bs.drop i = b0 +: b1 +: b2 +: b3 +: bs.drop (i + 4) := by
                                          rw [ByteString.drop_eq_getElem_cons hq,
                                            ByteString.drop_eq_getElem_cons hq1,
                                            ByteString.drop_eq_getElem_cons hq2,
                                            ByteString.drop_eq_getElem_cons hq3]
                                        exact ⟨by omega, by omega,
                                          by rw [hdr, hd, heF4]; exact Utf8Char.four₂ h1a h1b h2a h2b h3a h3b,
                                          by have := lt_length_of_getElem? hq3; omega⟩
                                      · rw [ite_eq_right hcond] at h
                                        simp at h
                        · rw [ite_eq_right heF4] at h
                          simp at h
  · have hnone : utf8Step bs i stop = none := by
      unfold utf8Step
      rw [dite_eq_right hi]
    rw [hnone] at h
    simp at h


/-! ## The width of a character, and the converse of the step contract -/

/-- A character is a fixed byte width: the head plus a tail. -/
theorem utf8Char_shape {b : Bytes} {c : Nat} {r : Bytes} (h : Utf8Char b c r) :
    ∃ w : Nat, 1 ≤ w ∧ b.length = r.length + w ∧ b.drop w = r := by
  cases h with
  | one hlt => exact ⟨1, by omega, by rw [ByteString.length_cons], by simp⟩
  | two _ _ _ _ =>
      exact ⟨2, by omega, by rw [ByteString.length_cons, ByteString.length_cons] <;> omega, by simp⟩
  | three₀ _ _ _ _ =>
      exact ⟨3, by omega,
        by rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons] <;> omega,
        by simp⟩
  | three₁ _ _ _ _ _ _ =>
      exact ⟨3, by omega,
        by rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons] <;> omega,
        by simp⟩
  | three₂ _ _ _ _ =>
      exact ⟨3, by omega,
        by rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons] <;> omega,
        by simp⟩
  | three₃ _ _ _ _ _ _ =>
      exact ⟨3, by omega,
        by rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons] <;> omega,
        by simp⟩
  | four₀ _ _ _ _ _ _ =>
      exact ⟨4, by omega,
        by rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons] <;> omega, by simp⟩
  | four₁ _ _ _ _ _ _ _ _ =>
      exact ⟨4, by omega,
        by rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons] <;> omega, by simp⟩
  | four₂ _ _ _ _ _ _ =>
      exact ⟨4, by omega,
        by rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons] <;> omega, by simp⟩

/-- A character at `bs.drop i` with the document-length bound pins the consumed
width, and the step returns it. -/
theorem utf8Step_of_utf8Char {bs : Bytes} {i stop c k : Nat}
    (hchar : Utf8Char (bs.drop i) c ((bs.drop i).drop k))
    (hstop : i + k ≤ stop) (hlen : i + k ≤ bs.length) :
    utf8Step bs i stop = some (c, k) := by
  generalize hb : bs.drop i = b at hchar
  generalize hk3 : b.drop k = r at hchar
  cases hchar with
  | one hlt =>
      rename_i b0
      have hbk : k ≤ (b0 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (b0 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen1 : (b0 +: r).length = r.length + 1 := by rw [ByteString.length_cons]
      have hk1 : k = 1 := by omega
      rw [hk1]
      exact utf8Step_one (getElem?_of_drop_cons hb) hlt (by omega)
  | two h0 h0' h1 h1' =>
      rename_i b0 b1
      have hbk : k ≤ (b0 +: b1 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (b0 +: b1 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen2 : (b0 +: b1 +: r).length = r.length + 2 := by
        rw [ByteString.length_cons, ByteString.length_cons]
      have hk2 : k = 2 := by omega
      rw [hk2]
      exact utf8Step_two hb h0 h0' h1 h1' rfl (by omega)
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hbk : k ≤ (0xE0 +: b1 +: b2 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (0xE0 +: b1 +: b2 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen3 : (0xE0 +: b1 +: b2 +: r).length = r.length + 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      have hk3' : k = 3 := by omega
      rw [hk3']
      exact utf8Step_three0 hb (by decide) rfl h1 h1' h2 h2' rfl (by omega)
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      have hbk : k ≤ (b0 +: b1 +: b2 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (b0 +: b1 +: b2 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen3 : (b0 +: b1 +: b2 +: r).length = r.length + 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      have hk3' : k = 3 := by omega
      rw [hk3']
      exact utf8Step_three1 hb h0 h0' h1 h1' h2 h2' rfl (by omega)
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hbk : k ≤ (0xED +: b1 +: b2 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (0xED +: b1 +: b2 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen3 : (0xED +: b1 +: b2 +: r).length = r.length + 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      have hk3' : k = 3 := by omega
      rw [hk3']
      exact utf8Step_three2 hb (by decide) rfl h1 h1' h2 h2' rfl (by omega)
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i b0 b1 b2
      have hbk : k ≤ (b0 +: b1 +: b2 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (b0 +: b1 +: b2 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen3 : (b0 +: b1 +: b2 +: r).length = r.length + 3 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
      have hk3' : k = 3 := by omega
      rw [hk3']
      exact utf8Step_three3 hb h0 h0' h1 h1' h2 h2' rfl (by omega)
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hbk : k ≤ (0xF0 +: b1 +: b2 +: b3 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (0xF0 +: b1 +: b2 +: b3 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen4 : (0xF0 +: b1 +: b2 +: b3 +: r).length = r.length + 4 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons]
      have hk4 : k = 4 := by omega
      rw [hk4]
      exact utf8Step_four0 hb (by decide) rfl h1 h1' h2 h2' h3 h3' rfl (by omega)
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i b0 b1 b2 b3
      have hbk : k ≤ (b0 +: b1 +: b2 +: b3 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (b0 +: b1 +: b2 +: b3 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen4 : (b0 +: b1 +: b2 +: b3 +: r).length = r.length + 4 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons]
      have hk4 : k = 4 := by omega
      rw [hk4]
      exact utf8Step_four1 hb h0 h0' h1 h1' h2 h2' h3 h3' rfl (by omega)
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hbk : k ≤ (0xF4 +: b1 +: b2 +: b3 +: r).length := by
        rw [← hb, ByteString.length_drop] <;> omega
      have hsub : (0xF4 +: b1 +: b2 +: b3 +: r).length - k = r.length := by
        have h := congrArg ByteString.length hk3
        rwa [ByteString.length_drop] at h
      have hlen4 : (0xF4 +: b1 +: b2 +: b3 +: r).length = r.length + 4 := by
        rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
          ByteString.length_cons]
      have hk4 : k = 4 := by omega
      rw [hk4]
      exact utf8Step_four2 hb (by decide) rfl h1 h1' h2 h2' h3 h3' rfl (by omega)

/-- The corrected one-character step contract.  The document-length conjunct is
what pins `k` to the character's own width; without it `utf8Step_spec` is false
at a character that ends the document. -/
theorem utf8Step_spec_fixed (bs : Bytes) (i stop c k : Nat) :
    (utf8Step bs i stop = some (c, k) ↔
      i + k ≤ stop ∧ k ≠ 0 ∧
      Utf8Char (bs.drop i) c ((bs.drop i).drop k) ∧
      i + k ≤ bs.length) := by
  constructor
  · intro h
    exact utf8Step_forward h
  · rintro ⟨hstop, -, hchar, hlen⟩
    exact utf8Step_of_utf8Char hchar hstop hlen


/-! ## Witnesses for the step contract -/

example : utf8Step (ByteString.literal [0xC3, 0xA9]) 0 2 = some (0xE9, 2) := by
  decide +kernel

example : utf8Step (ByteString.literal [0xF0, 0x9F, 0x98, 0x80]) 0 4 = some (0x1F600, 4) := by
  decide +kernel

example : utf8Step (ByteString.literal [0xC3]) 0 1 = none := by
  decide +kernel

-- The corrected contract is non-vacuous in both directions at a two-byte unit.
example : (utf8Step (ByteString.literal [0xC3, 0xA9]) 0 2 = some (0xE9, 2)) ↔
    (0 + 2 ≤ 2 ∧ 2 ≠ 0 ∧
      Utf8Char ((ByteString.literal [0xC3, 0xA9]).drop 0) 0xE9
        (((ByteString.literal [0xC3, 0xA9]).drop 0).drop 2) ∧ 0 + 2 ≤ 2) :=
  utf8Step_spec_fixed _ _ _ _ _

#print axioms utf8Step_one
#print axioms utf8Step_two
#print axioms utf8Step_three0
#print axioms utf8Step_three1
#print axioms utf8Step_three2
#print axioms utf8Step_three3
#print axioms utf8Step_four0
#print axioms utf8Step_four1
#print axioms utf8Step_four2
#print axioms utf8Step_forward
#print axioms utf8Char_shape
#print axioms utf8Step_of_utf8Char
#print axioms utf8Step_spec_fixed

/-! ## The whole-document strict-UTF-8 decision -/

/-- A suffix is empty exactly when the index is past the end. -/
theorem drop_eq_empty_iff (bs : Bytes) (i : Nat) : bs.drop i = empty ↔ bs.length ≤ i := by
  constructor
  · intro h
    have h1 : (bs.drop i).length = 0 := by rw [h]; rfl
    rw [ByteString.length_drop] at h1
    omega
  · intro h
    have h1 : (bs.drop i).length = 0 := by rw [ByteString.length_drop]; omega
    have h2 : (bs.drop i).toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [ByteString.toList_length]; exact h1)
    exact ByteString.eq_of_toList_eq (a := bs.drop i) (b := empty)
      (by rw [ByteString.toList_empty]; exact h2)

/-- The empty byte string reads exactly the empty code-point list. -/
theorem utf8Reads_empty_iff (cs : List Nat) : Utf8Reads ByteString.empty cs ↔ cs = [] := by
  constructor
  · intro h
    cases h with
    | nil => rfl
    | cons hc _ => cases hc
  · intro h
    subst h
    exact Utf8Reads.nil

/-- The fuel of `strictUtf8From` is adequate: from `i`, with at least
`bs.length - i` fuel, the decision is strict UTF-8 of the suffix. -/
theorem strictUtf8From_spec (bs : Bytes) (i fuel : Nat) (hfuel : bs.length - i ≤ fuel) :
    (strictUtf8From bs i fuel = true ↔ Utf8Chars (bs.drop i)) := by
  induction fuel generalizing i with
  | zero =>
      have hi : bs.length ≤ i := by omega
      have hdrop : bs.drop i = ByteString.empty := (drop_eq_empty_iff bs i).mpr hi
      rw [strictUtf8From]
      rw [decide_eq_true_iff]
      constructor
      · intro _; rw [hdrop]; exact Utf8Spans.nil ByteString.empty
      · intro _; exact hi
  | succ fuel ih =>
      rw [strictUtf8From]
      by_cases hge : i ≥ bs.length
      · rw [ite_eq_left hge]
        constructor
        · intro _
          rw [(drop_eq_empty_iff bs i).mpr hge]
          exact Utf8Spans.nil ByteString.empty
        · intro _; rfl
      · rw [ite_eq_right hge]
        cases hs : utf8Step bs i bs.length with
        | none =>
            simp only [hs]
            constructor
            · intro hf; simp at hf
            · intro hchars
              have hne : bs.drop i ≠ ByteString.empty :=
                fun h => hge ((drop_eq_empty_iff bs i).mp h)
              rcases utf8Spans_cases hchars with hnil | ⟨b', c', hchar, hrest⟩
              · exact absurd hnil.symm hne
              · obtain ⟨w, hw1, hwlen, hwdrop⟩ := utf8Char_shape hchar
                have hl : (bs.drop i).length = bs.length - i := ByteString.length_drop bs i
                have hstopw : i + w ≤ bs.length := by omega
                have hstep : utf8Step bs i bs.length = some (c', w) := by
                  refine utf8Step_of_utf8Char ?_ hstopw hstopw
                  rw [hwdrop]; exact hchar
                rw [hstep] at hs
                simp at hs
        | some p =>
            obtain ⟨c, k⟩ := p
            simp only [hs]
            have hfwd := utf8Step_forward hs
            obtain ⟨hstopk, hk0, hchar, hlenk⟩ := hfwd
            have hfuel' : bs.length - (i + k) ≤ fuel := by omega
            rw [ih (i + k) hfuel']
            constructor
            · intro hc
              have hd : (bs.drop i).drop k = bs.drop (i + k) :=
                ByteString.drop_drop (bs := bs) (i := k) (j := i)
              have hchar' : Utf8Char (bs.drop i) c (bs.drop (i + k)) := by
                rw [← hd]; exact hchar
              exact Utf8Spans.char hchar' hc
            · intro hc
              rcases utf8Spans_cases hc with hnil | ⟨b', c', hchar', hrest⟩
              · have hne : bs.drop i ≠ ByteString.empty :=
                  fun h => hge ((drop_eq_empty_iff bs i).mp h)
                exact absurd hnil.symm hne
              · obtain ⟨w, hw1, hwlen, hwdrop⟩ := utf8Char_shape hchar'
                have hl : (bs.drop i).length = bs.length - i := ByteString.length_drop bs i
                have hstopw : i + w ≤ bs.length := by omega
                have hstep : utf8Step bs i bs.length = some (c', w) := by
                  refine utf8Step_of_utf8Char ?_ hstopw hstopw
                  rw [hwdrop]; exact hchar'
                rw [hs] at hstep
                have hp : (c, k) = (c', w) := Option.some.inj hstep
                injection hp with hcc hkk
                have hb' : b' = bs.drop (i + k) := by
                  rw [← hwdrop, ← hkk]
                  rw [ByteString.drop_drop]
                rw [← hb']
                exact hrest

/-- `strictUtf8` accepts exactly the strict UTF-8 documents. -/
theorem strictUtf8_iff_holds : strictUtf8_iff := by
  intro bs
  show strictUtf8From bs 0 bs.length = true ↔ Utf8Chars (bs.drop 0)
  rw [ByteString.drop_zero]
  exact strictUtf8From_spec bs 0 bs.length (by omega)

/-! ## Witnesses for the document decision -/

example : strictUtf8 (ByteString.literal [0xC3, 0xA9]) = true := by decide +kernel

example : strictUtf8 (ByteString.literal [0xFF]) = false := by decide +kernel

example : strictUtf8 (ByteString.literal [0xED, 0xA0, 0x80]) = false := by decide +kernel

example : Utf8Chars (ByteString.literal [0x61, 0xC3, 0xA9]) := by
  have h1 : Utf8Char (ByteString.literal [0x61, 0xC3, 0xA9]) 0x61
      (ByteString.literal [0xC3, 0xA9]) := by
    have hd : ByteString.literal [0x61, 0xC3, 0xA9] = 0x61 +: ByteString.literal [0xC3, 0xA9] := by
      decide +kernel
    rw [hd]
    exact Utf8Char.one (by decide)
  have h2 : Utf8Char (ByteString.literal [0xC3, 0xA9]) 0xE9 ByteString.empty := by
    have hd : ByteString.literal [0xC3, 0xA9] = 0xC3 +: 0xA9 +: ByteString.empty := by
      decide +kernel
    rw [hd]
    have hc : ((0xC3 : UInt8).toNat - 0xC0) * 0x40 + ((0xA9 : UInt8).toNat - 0x80) = 0xE9 := by
      decide
    rw [← hc]
    exact Utf8Char.two (by decide) (by decide) (by decide) (by decide)
  exact Utf8Spans.char h1 (Utf8Spans.char h2 (Utf8Spans.nil ByteString.empty))

-- The decision and the relation agree on the non-vacuous witness.
example : strictUtf8 (ByteString.literal [0x61, 0xC3, 0xA9]) = true :=
   (strictUtf8_iff_holds (ByteString.literal [0x61, 0xC3, 0xA9])).mpr (by
    have h1 : Utf8Char (ByteString.literal [0x61, 0xC3, 0xA9]) 0x61
        (ByteString.literal [0xC3, 0xA9]) := by
      have hd : ByteString.literal [0x61, 0xC3, 0xA9] = 0x61 +: ByteString.literal [0xC3, 0xA9] := by
        decide +kernel
      rw [hd]
      exact Utf8Char.one (by decide)
    have h2 : Utf8Char (ByteString.literal [0xC3, 0xA9]) 0xE9 ByteString.empty := by
      have hd : ByteString.literal [0xC3, 0xA9] = 0xC3 +: 0xA9 +: ByteString.empty := by
        decide +kernel
      rw [hd]
      have hc : ((0xC3 : UInt8).toNat - 0xC0) * 0x40 + ((0xA9 : UInt8).toNat - 0x80) = 0xE9 := by
        decide
      rw [← hc]
      exact Utf8Char.two (by decide) (by decide) (by decide) (by decide)
    exact Utf8Spans.char h1 (Utf8Spans.char h2 (Utf8Spans.nil ByteString.empty)))

#print axioms drop_eq_empty_iff
#print axioms utf8Reads_empty_iff
#print axioms strictUtf8From_spec
#print axioms strictUtf8_iff_holds

/-! ## The body decoder and the reading relation -/

/-- Peeling the first byte of a taken prefix. -/
theorem exists_cons_of_take_eq_cons {b : Bytes} {n : Nat} {a : UInt8} {rest : Bytes}
    (h : b.take n = a +: rest) :
    ∃ b' : Bytes, 1 ≤ n ∧ b = a +: b' ∧ rest = b'.take (n - 1) := by
  have hlist : b.toList.take n = a :: rest.toList := by
    rw [← ByteString.toList_take, h, ByteString.toList_cons]
  have hn : n ≠ 0 := by
    intro hn0
    rw [hn0, List.take_zero] at hlist
    simp at hlist
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  cases hb : b.toList with
  | nil =>
      rw [hb, List.take_nil] at hlist
      simp at hlist
  | cons x xs =>
      rw [hb, List.take_succ_cons] at hlist
      obtain ⟨hxa, hrtl⟩ := List.cons.inj hlist
      refine ⟨ByteString.literal xs, by omega, ?_, ?_⟩
      · apply ByteString.eq_of_toList_eq
        rw [ByteString.toList_cons, ByteString.toList_literal, hb, hxa]
      · apply ByteString.eq_of_toList_eq
        rw [ByteString.toList_take, ByteString.toList_literal]
        rw [show m.succ - 1 = m from rfl]
        exact hrtl.symm

/-- The window identity: a slice's drop is the drop of its take. -/
theorem take_drop_window (b : Bytes) {k n : Nat} (hkn : k ≤ n) :
    (b.take n).drop k = (b.drop k).take (n - k) := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_drop, ByteString.toList_take, ByteString.toList_take,
    ByteString.toList_drop]
  have h := List.take_drop (i := n - k) (j := k) (l := b.toList)
  rw [Nat.add_sub_of_le hkn] at h
  exact h.symm

/-- A character restricted to a long-enough window is still that character. -/
theorem utf8Char_take {b : Bytes} {c : Nat} {r : Bytes} (h : Utf8Char b c r)
    (k n : Nat) (hlen : b.length = r.length + k) (hkn : k ≤ n) :
    Utf8Char (b.take n) c ((b.take n).drop k) := by
  cases h with
  | one hlt =>
      rename_i lead
      have hk : k = 1 := by
        have h1 : (lead +: r).length = r.length + 1 := by rw [ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [ByteString.take_succ_cons, drop_one_eq]
      exact Utf8Char.one hlt
  | two h0 h0' h1 h1' =>
      rename_i lead b1
      have hk : k = 2 := by
        have h2 : (lead +: b1 +: r).length = r.length + 2 := by
          rw [ByteString.length_cons, ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
      rw [show m + 2 = (m + 1) + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, drop_two_eq]
      exact Utf8Char.two h0 h0' h1 h1'
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hk : k = 3 := by
        have h3 : (0xE0 +: b1 +: b2 +: r).length = r.length + 3 := by
          rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
      rw [show m + 3 = (m + 1) + 1 + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, ByteString.take_succ_cons, drop_three_eq]
      exact Utf8Char.three₀ h1 h1' h2 h2'
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      have hk : k = 3 := by
        have h3 : (lead +: b1 +: b2 +: r).length = r.length + 3 := by
          rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
      rw [show m + 3 = (m + 1) + 1 + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, ByteString.take_succ_cons, drop_three_eq]
      exact Utf8Char.three₁ h0 h0' h1 h1' h2 h2'
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hk : k = 3 := by
        have h3 : (0xED +: b1 +: b2 +: r).length = r.length + 3 := by
          rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
      rw [show m + 3 = (m + 1) + 1 + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, ByteString.take_succ_cons, drop_three_eq]
      exact Utf8Char.three₂ h1 h1' h2 h2'
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      have hk : k = 3 := by
        have h3 : (lead +: b1 +: b2 +: r).length = r.length + 3 := by
          rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
      rw [show m + 3 = (m + 1) + 1 + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, ByteString.take_succ_cons, drop_three_eq]
      exact Utf8Char.three₃ h0 h0' h1 h1' h2 h2'
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hk : k = 4 := by
        have h4 : (0xF0 +: b1 +: b2 +: b3 +: r).length = r.length + 4 := by
          rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
            ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ n)
      rw [show m + 4 = (m + 1) + 1 + 1 + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, ByteString.take_succ_cons, ByteString.take_succ_cons,
        drop_four_eq]
      exact Utf8Char.four₀ h1 h1' h2 h2' h3 h3'
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i lead b1 b2 b3
      have hk : k = 4 := by
        have h4 : (lead +: b1 +: b2 +: b3 +: r).length = r.length + 4 := by
          rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
            ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ n)
      rw [show m + 4 = (m + 1) + 1 + 1 + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, ByteString.take_succ_cons, ByteString.take_succ_cons,
        drop_four_eq]
      exact Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3'
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hk : k = 4 := by
        have h4 : (0xF4 +: b1 +: b2 +: b3 +: r).length = r.length + 4 := by
          rw [ByteString.length_cons, ByteString.length_cons, ByteString.length_cons,
            ByteString.length_cons]
        omega
      subst hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ n)
      rw [show m + 4 = (m + 1) + 1 + 1 + 1 from rfl, ByteString.take_succ_cons,
        ByteString.take_succ_cons, ByteString.take_succ_cons, ByteString.take_succ_cons,
        drop_four_eq]
      exact Utf8Char.four₂ h1 h1' h2 h2' h3 h3'

/-- A character read through a prefix window extends to the whole byte string,
and the window's tail is the character's own tail taken from the window. -/
theorem utf8Char_take_inv {b : Bytes} {c : Nat} {r : Bytes} {n : Nat}
    (h : Utf8Char (b.take n) c r) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧ Utf8Char b c (b.drop k) ∧ r = (b.drop k).take (n - k) := by
  generalize hb : b.take n = t at h
  cases h with
  | one hlt =>
      rename_i lead
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      refine ⟨1, by omega, hpos, ?_, ?_⟩
      · rw [hbt, drop_one_eq]; exact Utf8Char.one hlt
      · rw [hrt, hbt, drop_one_eq]
  | two h0 h0' h1 h1' =>
      rename_i lead b1
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      have hge2 : 2 ≤ n := by omega
      refine ⟨2, by omega, hge2, ?_, ?_⟩
      · rw [hbt, hbt2, drop_two_eq]; exact Utf8Char.two h0 h0' h1 h1'
      · rw [Nat.sub_sub] at hrt2
        rw [hrt2, hbt, hbt2, drop_two_eq]
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      obtain ⟨b''', hpos3, hbt3, hrt3⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt2; exact hrt2.symm)
      have hge3 : 3 ≤ n := by omega
      refine ⟨3, by omega, hge3, ?_, ?_⟩
      · rw [hbt, hbt2, hbt3, drop_three_eq]; exact Utf8Char.three₀ h1 h1' h2 h2'
      · rw [Nat.sub_sub] at hrt3
        rw [hrt3, hbt, hbt2, hbt3, drop_three_eq]
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      obtain ⟨b''', hpos3, hbt3, hrt3⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt2; exact hrt2.symm)
      have hge3 : 3 ≤ n := by omega
      refine ⟨3, by omega, hge3, ?_, ?_⟩
      · rw [hbt, hbt2, hbt3, drop_three_eq]; exact Utf8Char.three₁ h0 h0' h1 h1' h2 h2'
      · rw [Nat.sub_sub] at hrt3
        rw [hrt3, hbt, hbt2, hbt3, drop_three_eq]
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      obtain ⟨b''', hpos3, hbt3, hrt3⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt2; exact hrt2.symm)
      have hge3 : 3 ≤ n := by omega
      refine ⟨3, by omega, hge3, ?_, ?_⟩
      · rw [hbt, hbt2, hbt3, drop_three_eq]; exact Utf8Char.three₂ h1 h1' h2 h2'
      · rw [Nat.sub_sub] at hrt3
        rw [hrt3, hbt, hbt2, hbt3, drop_three_eq]
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      obtain ⟨b''', hpos3, hbt3, hrt3⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt2; exact hrt2.symm)
      have hge3 : 3 ≤ n := by omega
      refine ⟨3, by omega, hge3, ?_, ?_⟩
      · rw [hbt, hbt2, hbt3, drop_three_eq]; exact Utf8Char.three₃ h0 h0' h1 h1' h2 h2'
      · rw [Nat.sub_sub] at hrt3
        rw [hrt3, hbt, hbt2, hbt3, drop_three_eq]
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      obtain ⟨b''', hpos3, hbt3, hrt3⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt2; exact hrt2.symm)
      obtain ⟨b4, hpos4, hbt4, hrt4⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt3; exact hrt3.symm)
      have hge4 : 4 ≤ n := by omega
      refine ⟨4, by omega, hge4, ?_, ?_⟩
      · rw [hbt, hbt2, hbt3, hbt4, drop_four_eq]; exact Utf8Char.four₀ h1 h1' h2 h2' h3 h3'
      · rw [Nat.sub_sub] at hrt4
        rw [hrt4, hbt, hbt2, hbt3, hbt4, drop_four_eq]
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i lead b1 b2 b3
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      obtain ⟨b''', hpos3, hbt3, hrt3⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt2; exact hrt2.symm)
      obtain ⟨b4, hpos4, hbt4, hrt4⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt3; exact hrt3.symm)
      have hge4 : 4 ≤ n := by omega
      refine ⟨4, by omega, hge4, ?_, ?_⟩
      · rw [hbt, hbt2, hbt3, hbt4, drop_four_eq]; exact Utf8Char.four₁ h0 h0' h1 h1' h2 h2' h3 h3'
      · rw [Nat.sub_sub] at hrt4
        rw [hrt4, hbt, hbt2, hbt3, hbt4, drop_four_eq]
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      obtain ⟨b', hpos, hbt, hrt⟩ := exists_cons_of_take_eq_cons hb
      obtain ⟨b'', hpos2, hbt2, hrt2⟩ := exists_cons_of_take_eq_cons hrt.symm
      obtain ⟨b''', hpos3, hbt3, hrt3⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt2; exact hrt2.symm)
      obtain ⟨b4, hpos4, hbt4, hrt4⟩ :=
        exists_cons_of_take_eq_cons (by rw [Nat.sub_sub] at hrt3; exact hrt3.symm)
      have hge4 : 4 ≤ n := by omega
      refine ⟨4, by omega, hge4, ?_, ?_⟩
      · rw [hbt, hbt2, hbt3, hbt4, drop_four_eq]; exact Utf8Char.four₂ h1 h1' h2 h2' h3 h3'
      · rw [Nat.sub_sub] at hrt4
        rw [hrt4, hbt, hbt2, hbt3, hbt4, drop_four_eq]

theorem utf8Reads_take_char {b : Bytes} {c : Nat} {r : Bytes} {cs : List Nat} {m k : Nat}
    (hchar : Utf8Char b c r) (hlen : b.length = r.length + k) (hdrop : b.drop k = r)
    (hr : Utf8Reads (r.take m) cs) :
    Utf8Reads (b.take (k + m)) (c :: cs) := by
  have hkn : k ≤ k + m := Nat.le_add_right k m
  have ht := utf8Char_take hchar k (k + m) hlen hkn
  have hw : (b.take (k + m)).drop k = r.take m := by
    rw [take_drop_window b hkn, hdrop]
    congr 1
    omega
  exact Utf8Reads.cons (by rwa [hw] at ht) hr

/-- A read list's empty tail case: an empty code-point list reads only the empty
byte string. -/
theorem utf8Reads_nil_tail {s : Bytes} {cs : List Nat} (h : Utf8Reads s cs) (hcs : cs = []) :
    s = ByteString.empty := by
  subst hcs
  cases h with
  | nil => rfl

/-- The code-point reading of a nonempty list starts with one character. -/
theorem utf8Reads_cons_inv {s : Bytes} {c : Nat} {cs : List Nat}
    (h : Utf8Reads s (c :: cs)) : ∃ r : Bytes, Utf8Char s c r ∧ Utf8Reads r cs := by
  cases h with
  | cons hc hr => exact ⟨_, hc, hr⟩
/-- Every successful decode of a slice reads that slice. -/
theorem decodeBodyFrom_reads (bs : Bytes) (to fuel i : Nat) (cs : List Nat)
    (h : decodeBodyFrom bs to fuel i = some cs) :
    Utf8Reads ((bs.drop i).take (to - i)) cs := by
  induction fuel generalizing i cs with
  | zero =>
      rw [decodeBodyFrom] at h
      by_cases hge : i ≥ to
      · rw [ite_eq_left hge] at h
        have hcs : cs = [] := (Option.some.inj h).symm
        subst hcs
        have hsub : to - i = 0 := by omega
        rw [hsub, ByteString.take_zero]
        exact Utf8Reads.nil
      · rw [ite_eq_right hge] at h
        simp at h
  | succ fuel ih =>
      rw [decodeBodyFrom] at h
      by_cases hge : i ≥ to
      · rw [ite_eq_left hge] at h
        have hcs : cs = [] := (Option.some.inj h).symm
        subst hcs
        have hsub : to - i = 0 := by omega
        rw [hsub, ByteString.take_zero]
        exact Utf8Reads.nil
      · rw [ite_eq_right hge] at h
        cases hs : utf8Step bs i to with
        | none =>
            simp only [hs] at h
            simp at h
        | some p =>
            obtain ⟨c, k⟩ := p
            simp only [hs] at h
            cases hd : decodeBodyFrom bs to fuel (i + k) with
            | none =>
                simp only [hd, Option.map_none] at h
                simp at h
            | some cs' =>
                simp only [hd, Option.map_some] at h
                have hcs : cs = c :: cs' := (Option.some.inj h).symm
                subst hcs
                have hfwd := utf8Step_forward hs
                obtain ⟨hstop, hk0, hchar, hlen⟩ := hfwd
                have hih : Utf8Reads ((bs.drop (i + k)).take (to - (i + k))) cs' :=
                  ih (i + k) cs' hd
                have hdrop : (bs.drop i).drop k = bs.drop (i + k) :=
                  ByteString.drop_drop (bs := bs) (i := k) (j := i)
                have hleni : (bs.drop i).length = bs.length - i :=
                  ByteString.length_drop bs i
                have hlenk : ((bs.drop i).drop k).length = (bs.drop i).length - k :=
                  ByteString.length_drop (bs.drop i) k
                have hlenb : (bs.drop i).length = ((bs.drop i).drop k).length + k := by
                  omega
                have hreads' : Utf8Reads (((bs.drop i).drop k).take (to - i - k)) cs' := by
                  rw [hdrop, show to - i - k = to - (i + k) from by omega]
                  exact hih
                have hgoal := utf8Reads_take_char hchar hlenb rfl hreads'
                have hsum : k + (to - i - k) = to - i := by omega
                rwa [hsum] at hgoal

/-- Fuel adequacy for the decoder: from any `i` at most `to`, `to - i` fuel
decides the whole slice. -/
theorem decodeBodyFrom_spec_bwd (bs : Bytes) (to fuel i : Nat) (cs : List Nat)
    (hle : i ≤ to) (hlen : to ≤ bs.length) (hfuel : to - i ≤ fuel) :
    Utf8Reads ((bs.drop i).take (to - i)) cs → decodeBodyFrom bs to fuel i = some cs := by
  induction fuel generalizing i cs with
  | zero =>
      intro hreads
      have hieq : i = to := by omega
      rw [hieq] at hreads ⊢
      rw [decodeBodyFrom]
      rw [ite_eq_left (by omega : to ≥ to)]
      have hsub : to - to = 0 := Nat.sub_self to
      rw [hsub, ByteString.take_zero] at hreads
      rw [utf8Reads_empty_iff] at hreads
      rw [hreads]
  | succ fuel ih =>
      intro hreads
      rw [decodeBodyFrom]
      by_cases hge : i ≥ to
      · rw [ite_eq_left hge]
        have hsub : to - i = 0 := by omega
        rw [hsub, ByteString.take_zero] at hreads
        rw [utf8Reads_empty_iff] at hreads
        rw [hreads]
      · rw [ite_eq_right hge]
        have hne : (bs.drop i).take (to - i) ≠ ByteString.empty := by
          intro hnil
          have hlent : ((bs.drop i).take (to - i)).length = to - i := by
            rw [ByteString.length_take, ByteString.length_drop]; omega
          rw [hnil, ByteString.length_empty] at hlent
          omega
        cases cs with
        | nil =>
            have hempty : (bs.drop i).take (to - i) = ByteString.empty :=
              utf8Reads_nil_tail hreads rfl
            exact absurd hempty hne
        | cons c cs' =>
            obtain ⟨r, hchar, hrest⟩ := utf8Reads_cons_inv hreads
            obtain ⟨w, hw1, hwn, hchar_full, hr_eq⟩ := utf8Char_take_inv hchar
            have hstopw : i + w ≤ to := by omega
            have hlenw : i + w ≤ bs.length := by omega
            have hstep : utf8Step bs i to = some (c, w) :=
              utf8Step_of_utf8Char hchar_full hstopw hlenw
            simp only [hstep]
            have hle' : i + w ≤ to := hstopw
            have hfuel' : to - (i + w) ≤ fuel := by omega
            have hrw : ((bs.drop (i + w)).take (to - (i + w))) = r := by
              rw [show (bs.drop (i + w)) = (bs.drop i).drop w from
                (ByteString.drop_drop (bs := bs) (i := w) (j := i)).symm]
              rw [show to - (i + w) = to - i - w from by omega]
              exact hr_eq.symm
            have hreads' : Utf8Reads ((bs.drop (i + w)).take (to - (i + w))) cs' := by
              rwa [hrw]
            have hdec := ih (i + w) cs' hle' hfuel' hreads'
            rw [hdec]
            rfl

/-- The decoder's fuel is `to - lo`, which is adequate. -/
theorem decodeBodyFrom_spec (bs : Bytes) (to fuel i : Nat) (cs : List Nat)
    (hle : i ≤ to) (hlen : to ≤ bs.length) (hfuel : to - i ≤ fuel) :
    (decodeBodyFrom bs to fuel i = some cs ↔
      Utf8Reads ((bs.drop i).take (to - i)) cs) :=
  ⟨fun h => decodeBodyFrom_reads bs to fuel i cs h,
    fun h => decodeBodyFrom_spec_bwd bs to fuel i cs hle hlen hfuel h⟩


/-- The corrected body contract: the slice `[lo, to)` decodes to `cs` exactly
when it reads as strict UTF-8 with code points `cs`.  (The original statement
lacks `to ≤ bs.length`, where the decoder consumes nothing and the slice is
truncated.) -/
theorem decodeBody_spec_fixed (bs : Bytes) (lo to : Nat) (cs : List Nat)
    (hto : to ≤ bs.length) :
    (decodeBody bs lo to = some cs ↔ Utf8Reads ((bs.drop lo).take (to - lo)) cs) := by
  unfold decodeBody
  by_cases hle : lo ≤ to
  · exact decodeBodyFrom_spec bs to (to - lo) lo cs hle hto (by omega)
  · have hge : lo ≥ to := by omega
    have hzero : to - lo = 0 := by omega
    rw [hzero, decodeBodyFrom, ite_eq_left hge, ByteString.take_zero]
    rw [utf8Reads_empty_iff]
    constructor
    · intro h; exact (Option.some.inj h).symm
    · intro h; rw [h]

/-! ## Witnesses for the body decoder -/

example : decodeBody (ByteString.literal [0x22, 0x61, 0x22]) 1 2 = some [0x61] := by
  decide +kernel

example : decodeBody (ByteString.literal [0xC3, 0xA9]) 0 2 = some [0xE9] := by
  decide +kernel

example : decodeBody (ByteString.literal [0xC3]) 0 1 = none := by
  decide +kernel

-- The corrected contract at a concrete slice, including the `to ≤ length` side.
example : (decodeBody (ByteString.literal [0x22, 0x61, 0x22]) 1 2 = some [0x61]) ↔
    Utf8Reads (((ByteString.literal [0x22, 0x61, 0x22]).drop 1).take (2 - 1)) [0x61] :=
  decodeBody_spec_fixed _ 1 2 _ (by decide)

#print axioms exists_cons_of_take_eq_cons
#print axioms take_drop_window
#print axioms utf8Char_take
#print axioms utf8Char_take_inv
#print axioms utf8Reads_take_char
#print axioms decodeBodyFrom_reads
#print axioms decodeBodyFrom_spec_bwd
#print axioms decodeBodyFrom_spec
#print axioms utf8Reads_nil_tail
#print axioms utf8Reads_cons_inv
#print axioms decodeBody_spec_fixed

/-! ## The body policy scan over a read byte string -/

open Zjson.ParserProof.StringBytes

/-- `List.drop` of one byte from a cons. -/
theorem list_drop_one_cons_nat (a : Nat) (l : List Nat) : List.drop 1 (a :: l) = l := rfl

/-- A non-detecting strict unit advances the policy scan by its width, leaving
`found` and `nc` untouched. -/
theorem twScanFrom_utf8Char_advance {b : Bytes} {c : Nat} {r : Bytes} (base : Nat)
    (h : Utf8Char b c r) (hcn : IsNoncharacter c = false) :
    ∃ w : Nat, 1 ≤ w ∧
      twScanFrom (b.toList.map UInt8.toNat) base false 0 =
        twScanFrom (r.toList.map UInt8.toNat) (base + w) false 0 := by
  cases h with
  | one hlt =>
      rename_i lead
      refine ⟨1, by omega, ?_⟩
      have hltn : lead.toNat < 0xED := by
        have h' : lead.toNat < ((0x80 : UInt8)).toNat := hlt
        have hl : ((0x80 : UInt8)).toNat = 0x80 := by decide
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [twScanFrom_skip hltn]
  | two h0 h0' h1 h1' =>
      rename_i lead b1
      refine ⟨2, by omega, ?_⟩
      have hlead : lead.toNat < 0xED := by
        have h' : lead.toNat ≤ ((0xDF : UInt8)).toNat := h0'
        have hl : ((0xDF : UInt8)).toNat = 0xDF := by decide
        omega
      have hb1 : b1.toNat < 0xED := by
        have h' : b1.toNat ≤ ((0xBF : UInt8)).toNat := h1'
        have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [twScanFrom_skip hlead,
        twScanFrom_skip hb1]
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      refine ⟨3, by omega, ?_⟩
      have hlit : ((0xE0 : UInt8)).toNat = 0xE0 := by decide
      have hb1 : b1.toNat < 0xED := by
        have h' : b1.toNat ≤ ((0xBF : UInt8)).toNat := h1'
        have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
        omega
      have hb2 : b2.toNat < 0xED := by
        have h' : b2.toNat ≤ ((0xBF : UInt8)).toNat := h2'
        have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [hlit,
        twScanFrom_skip (by decide : (0xE0 : Nat) < 0xED),
        twScanFrom_skip hb1, twScanFrom_skip hb2]
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      refine ⟨3, by omega, ?_⟩
      have hlead : lead.toNat < 0xED := by
        have h' : lead.toNat ≤ ((0xEC : UInt8)).toNat := h0'
        have hl : ((0xEC : UInt8)).toNat = 0xEC := by decide
        omega
      have hb1 : b1.toNat < 0xED := by
        have h' : b1.toNat ≤ ((0xBF : UInt8)).toNat := h1'
        have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
        omega
      have hb2 : b2.toNat < 0xED := by
        have h' : b2.toNat ≤ ((0xBF : UInt8)).toNat := h2'
        have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [twScanFrom_skip hlead,
        twScanFrom_skip hb1, twScanFrom_skip hb2]
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      refine ⟨3, by omega, ?_⟩
      have hlit : ((0xED : UInt8)).toNat = 0xED := by decide
      have hnosur : ¬ ((0xA0 : Nat) ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) := by
        rintro ⟨ha, hb⟩
        have h' : b1.toNat ≤ ((0x9F : UInt8)).toNat := h1'
        have hl : ((0x9F : UInt8)).toNat = 0x9F := by decide
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [hlit,
        twScanFrom_ed_nosur hnosur, list_drop_one_cons_nat]
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      refine ⟨3, by omega, ?_⟩
      have hge : 0xED ≤ lead.toNat := by
        have h' : ((0xEE : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xEE : UInt8)).toNat = 0xEE := by decide
        omega
      have hne : lead.toNat ≠ 0xED := by
        have h' : ((0xEE : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xEE : UInt8)).toNat = 0xEE := by decide
        omega
      have hlt : lead.toNat < 0xF0 := by
        have h' : lead.toNat ≤ ((0xEF : UInt8)).toNat := h0'
        have hl : ((0xEF : UInt8)).toNat = 0xEF := by decide
        omega
      have hnc' : ¬ (IsNoncharacter (cp3 lead.toNat b1.toNat b2.toNat) = true) := by
        show ¬ (IsNoncharacter
          ((lead.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) = true)
        rw [hcn]; simp
      simp only [ByteString.toList_cons, List.map_cons]
      rw [twScanFrom_three hge hne hlt, if_neg hnc']
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      refine ⟨4, by omega, ?_⟩
      have hlit : ((0xF0 : UInt8)).toNat = 0xF0 := by decide
      have hns : ¬ IsSurrogateCp (cp4 0xF0 b1.toNat b2.toNat b3.toNat) := by
        unfold IsSurrogateCp cp4
        have h1n : (0x90 : Nat) ≤ b1.toNat := by
          have h' : ((0x90 : UInt8)).toNat ≤ b1.toNat := h1
          have hl : ((0x90 : UInt8)).toNat = 0x90 := by decide
          omega
        have h2n : (0x80 : Nat) ≤ b2.toNat := by
          have h' : ((0x80 : UInt8)).toNat ≤ b2.toNat := h2
          have hl : ((0x80 : UInt8)).toNat = 0x80 := by decide
          omega
        have h3n : (0x80 : Nat) ≤ b3.toNat := by
          have h' : ((0x80 : UInt8)).toNat ≤ b3.toNat := h3
          have hl : ((0x80 : UInt8)).toNat = 0x80 := by decide
          omega
        omega
      have hcp : cp4 0xF0 b1.toNat b2.toNat b3.toNat =
          (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
        unfold cp4
        omega
      have hnc' : ¬ (IsNoncharacter (cp4 0xF0 b1.toNat b2.toNat b3.toNat) = true) := by
        rw [hcp, hcn]
        simp
      simp only [ByteString.toList_cons, List.map_cons]
      rw [hlit,
        twScanFrom_four (by decide : (0xED : Nat) ≤ 0xF0)
          (by decide : (0xF0 : Nat) ≠ 0xED)
          (by decide : ¬ (0xF0 : Nat) < 0xF0) (by decide : (0xF0 : Nat) < 0xF5),
        if_neg hns, if_neg hnc']
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i lead b1 b2 b3
      refine ⟨4, by omega, ?_⟩
      have hge : 0xED ≤ lead.toNat := by
        have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
        omega
      have hne : lead.toNat ≠ 0xED := by
        have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
        omega
      have hge3 : ¬ lead.toNat < 0xF0 := by
        have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
        omega
      have hlt : lead.toNat < 0xF5 := by
        have h' : lead.toNat ≤ ((0xF3 : UInt8)).toNat := h0'
        have hl : ((0xF3 : UInt8)).toNat = 0xF3 := by decide
        omega
      have hns : ¬ IsSurrogateCp (cp4 lead.toNat b1.toNat b2.toNat b3.toNat) := by
        unfold IsSurrogateCp cp4
        have hln : (0xF1 : Nat) ≤ lead.toNat := by
          have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
          have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
          omega
        omega
      have hnc' : ¬ (IsNoncharacter (cp4 lead.toNat b1.toNat b2.toNat b3.toNat) = true) := by
        show ¬ (IsNoncharacter
          ((lead.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) = true)
        rw [hcn]; simp
      simp only [ByteString.toList_cons, List.map_cons]
      rw [twScanFrom_four hge hne hge3 hlt,
        if_neg hns, if_neg hnc']
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      refine ⟨4, by omega, ?_⟩
      have hlit : ((0xF4 : UInt8)).toNat = 0xF4 := by decide
      have hns : ¬ IsSurrogateCp (cp4 0xF4 b1.toNat b2.toNat b3.toNat) := by
        unfold IsSurrogateCp cp4
        omega
      have hnc' : ¬ (IsNoncharacter (cp4 0xF4 b1.toNat b2.toNat b3.toNat) = true) := by
        show ¬ (IsNoncharacter
          (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
            (b3.toNat - 0x80)) = true)
        rw [hcn]; simp
      simp only [ByteString.toList_cons, List.map_cons]
      rw [hlit,
        twScanFrom_four (by decide : (0xED : Nat) ≤ 0xF4)
          (by decide : (0xF4 : Nat) ≠ 0xED)
          (by decide : ¬ (0xF4 : Nat) < 0xF0) (by decide : (0xF4 : Nat) < 0xF5),
        if_neg hns, if_neg hnc']

/-- A strict unit whose code point is a noncharacter is recorded at its own
position. -/
theorem twScanFrom_utf8Char_detect {b : Bytes} {c : Nat} {r : Bytes} (base : Nat)
    (h : Utf8Char b c r) (hcn : IsNoncharacter c = true) :
    (twScanFrom (b.toList.map UInt8.toNat) base false 0).nonchar = true := by
  cases h with
  | one hlt =>
      rename_i lead
      have hltn : lead.toNat < 0x80 := by
        have h' : lead.toNat < ((0x80 : UInt8)).toNat := hlt
        have hl : ((0x80 : UInt8)).toNat = 0x80 := by decide
        omega
      have hf : IsNoncharacter lead.toNat = false := by
        apply isNoncharacter_false_of_lt; omega
      rw [hf] at hcn
      simp at hcn
  | two h0 h0' h1 h1' =>
      rename_i lead b1
      have hf : IsNoncharacter ((lead.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)) = false := by
        apply isNoncharacter_false_of_lt
        have h1n : lead.toNat ≤ 0xDF := by
          have h' : lead.toNat ≤ ((0xDF : UInt8)).toNat := h0'
          have hl : ((0xDF : UInt8)).toNat = 0xDF := by decide
          omega
        have h2n : b1.toNat ≤ 0xBF := by
          have h' : b1.toNat ≤ ((0xBF : UInt8)).toNat := h1'
          have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
          omega
        omega
      rw [hf] at hcn
      simp at hcn
  | three₀ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hf : IsNoncharacter ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) = false := by
        apply isNoncharacter_false_of_lt
        have h2n : b2.toNat ≤ 0xBF := by
          have h' : b2.toNat ≤ ((0xBF : UInt8)).toNat := h2'
          have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
          omega
        have h3n : b1.toNat ≤ 0xBF := by
          have h' : b1.toNat ≤ ((0xBF : UInt8)).toNat := h1'
          have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
          omega
        omega
      rw [hf] at hcn
      simp at hcn
  | three₁ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      have hf : IsNoncharacter
          ((lead.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) = false := by
        apply isNoncharacter_false_of_lt
        have h1n : lead.toNat ≤ 0xEC := by
          have h' : lead.toNat ≤ ((0xEC : UInt8)).toNat := h0'
          have hl : ((0xEC : UInt8)).toNat = 0xEC := by decide
          omega
        have h2n : b1.toNat ≤ 0xBF := by
          have h' : b1.toNat ≤ ((0xBF : UInt8)).toNat := h1'
          have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
          omega
        have h3n : b2.toNat ≤ 0xBF := by
          have h' : b2.toNat ≤ ((0xBF : UInt8)).toNat := h2'
          have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
          omega
        omega
      rw [hf] at hcn
      simp at hcn
  | three₂ h1 h1' h2 h2' =>
      rename_i b1 b2
      have hf : IsNoncharacter (0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) = false := by
        apply isNoncharacter_false_of_lt
        have h1n : b1.toNat ≤ 0x9F := by
          have h' : b1.toNat ≤ ((0x9F : UInt8)).toNat := h1'
          have hl : ((0x9F : UInt8)).toNat = 0x9F := by decide
          omega
        have h2n : b2.toNat ≤ 0xBF := by
          have h' : b2.toNat ≤ ((0xBF : UInt8)).toNat := h2'
          have hl : ((0xBF : UInt8)).toNat = 0xBF := by decide
          omega
        omega
      rw [hf] at hcn
      simp at hcn
  | three₃ h0 h0' h1 h1' h2 h2' =>
      rename_i lead b1 b2
      have hge : 0xED ≤ lead.toNat := by
        have h' : ((0xEE : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xEE : UInt8)).toNat = 0xEE := by decide
        omega
      have hne : lead.toNat ≠ 0xED := by
        have h' : ((0xEE : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xEE : UInt8)).toNat = 0xEE := by decide
        omega
      have hlt : lead.toNat < 0xF0 := by
        have h' : lead.toNat ≤ ((0xEF : UInt8)).toNat := h0'
        have hl : ((0xEF : UInt8)).toNat = 0xEF := by decide
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [twScanFrom_three hge hne hlt]
      rw [if_pos (by
        show IsNoncharacter
          ((lead.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) = true
        exact hcn)]
      rw [if_neg (by decide : ¬ ((false : Bool) = true))]
      exact ((twScanFrom_state (r.toList.map UInt8.toNat) (base + 3) true base).1 rfl).1
  | four₀ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hlit : ((0xF0 : UInt8)).toNat = 0xF0 := by decide
      have hns : ¬ IsSurrogateCp (cp4 0xF0 b1.toNat b2.toNat b3.toNat) := by
        unfold IsSurrogateCp cp4
        have h1n : (0x90 : Nat) ≤ b1.toNat := by
          have h' : ((0x90 : UInt8)).toNat ≤ b1.toNat := h1
          have hl : ((0x90 : UInt8)).toNat = 0x90 := by decide
          omega
        have h2n : (0x80 : Nat) ≤ b2.toNat := by
          have h' : ((0x80 : UInt8)).toNat ≤ b2.toNat := h2
          have hl : ((0x80 : UInt8)).toNat = 0x80 := by decide
          omega
        have h3n : (0x80 : Nat) ≤ b3.toNat := by
          have h' : ((0x80 : UInt8)).toNat ≤ b3.toNat := h3
          have hl : ((0x80 : UInt8)).toNat = 0x80 := by decide
          omega
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [hlit,
        twScanFrom_four (by decide : (0xED : Nat) ≤ 0xF0)
          (by decide : (0xF0 : Nat) ≠ 0xED)
          (by decide : ¬ (0xF0 : Nat) < 0xF0) (by decide : (0xF0 : Nat) < 0xF5)]
      rw [if_neg hns]
      rw [if_pos (by
        have hcp : cp4 0xF0 b1.toNat b2.toNat b3.toNat =
            (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) := by
          unfold cp4
          omega
        rw [hcp]
        exact hcn)]
      rw [if_neg (by decide : ¬ ((false : Bool) = true))]
      exact ((twScanFrom_state (r.toList.map UInt8.toNat) (base + 4) true base).1 rfl).1
  | four₁ h0 h0' h1 h1' h2 h2' h3 h3' =>
      rename_i lead b1 b2 b3
      have hge : 0xED ≤ lead.toNat := by
        have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
        omega
      have hne : lead.toNat ≠ 0xED := by
        have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
        omega
      have hge3 : ¬ lead.toNat < 0xF0 := by
        have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
        have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
        omega
      have hlt : lead.toNat < 0xF5 := by
        have h' : lead.toNat ≤ ((0xF3 : UInt8)).toNat := h0'
        have hl : ((0xF3 : UInt8)).toNat = 0xF3 := by decide
        omega
      have hns : ¬ IsSurrogateCp (cp4 lead.toNat b1.toNat b2.toNat b3.toNat) := by
        unfold IsSurrogateCp cp4
        have hln : (0xF1 : Nat) ≤ lead.toNat := by
          have h' : ((0xF1 : UInt8)).toNat ≤ lead.toNat := h0
          have hl : ((0xF1 : UInt8)).toNat = 0xF1 := by decide
          omega
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [twScanFrom_four hge hne hge3 hlt]
      rw [if_neg hns]
      rw [if_pos (by
        show IsNoncharacter
          ((lead.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
            (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) = true
        exact hcn)]
      rw [if_neg (by decide : ¬ ((false : Bool) = true))]
      exact ((twScanFrom_state (r.toList.map UInt8.toNat) (base + 4) true base).1 rfl).1
  | four₂ h1 h1' h2 h2' h3 h3' =>
      rename_i b1 b2 b3
      have hlit : ((0xF4 : UInt8)).toNat = 0xF4 := by decide
      have hns : ¬ IsSurrogateCp (cp4 0xF4 b1.toNat b2.toNat b3.toNat) := by
        unfold IsSurrogateCp cp4
        omega
      simp only [ByteString.toList_cons, List.map_cons]
      rw [hlit,
        twScanFrom_four (by decide : (0xED : Nat) ≤ 0xF4)
          (by decide : (0xF4 : Nat) ≠ 0xED)
          (by decide : ¬ (0xF4 : Nat) < 0xF0) (by decide : (0xF4 : Nat) < 0xF5)]
      rw [if_neg hns]
      rw [if_pos (by
        show IsNoncharacter
          (0x100000 + (b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
            (b3.toNat - 0x80)) = true
        exact hcn)]
      rw [if_neg (by decide : ¬ ((false : Bool) = true))]
      exact ((twScanFrom_state (r.toList.map UInt8.toNat) (base + 4) true base).1 rfl).1

/-- A read byte string with no noncharacter code point leaves the policy scan's
noncharacter flag clear. -/
theorem twScanFrom_utf8Reads_allfalse {b : Bytes} {cs : List Nat} (base : Nat)
    (h : Utf8Reads b cs) (hnc : ∀ c ∈ cs, IsNoncharacter c = false) :
    (twScanFrom (b.toList.map UInt8.toNat) base false 0).nonchar = false := by
  induction h generalizing base with
  | nil => simp [twScanFrom_nil]
  | cons hchar hreads ih =>
      obtain ⟨w, hw1, heq⟩ := twScanFrom_utf8Char_advance base hchar (hnc _ (by simp))
      rw [heq]
      exact ih (base + w) (fun c hc => hnc c (by simp [hc]))

/-- A read byte string containing a noncharacter code point sets the policy
scan's noncharacter flag. -/
theorem twScanFrom_utf8Reads_ex {b : Bytes} {cs : List Nat} (base : Nat)
    (h : Utf8Reads b cs) (hex : ∃ c ∈ cs, IsNoncharacter c = true) :
    (twScanFrom (b.toList.map UInt8.toNat) base false 0).nonchar = true := by
  induction h generalizing base with
  | nil => obtain ⟨c, hc, -⟩ := hex; simp at hc
  | cons hchar hreads ih =>
      rename_i bb rest cc cs'
      by_cases hcn : IsNoncharacter cc = true
      · exact twScanFrom_utf8Char_detect base hchar hcn
      · have hcf : IsNoncharacter cc = false := by
          cases hh : IsNoncharacter cc <;> simp_all
        obtain ⟨w, hw1, heq⟩ := twScanFrom_utf8Char_advance base hchar hcf
        rw [heq]
        apply ih (base + w)
        obtain ⟨c', hc', hnc'⟩ := hex
        rcases List.mem_cons.mp hc' with hhead | htail
        · rw [hhead] at hnc'
          rw [hcf] at hnc'
          simp at hnc'
        · exact ⟨c', htail, hnc'⟩

/-- The body policy scan contract: a successful decode of `[lo, to)` has no
noncharacter exactly when the scan finds none, and a found offset lies in the
slice. -/
theorem bodyNonchar_spec_holds : bodyNonchar_spec := by
  intro bs lo to cs k hdec
  let l : List UInt8 := ((bs.drop lo).take (to - lo)).toList
  let L : List Nat := l.map UInt8.toNat
  have hreads : Utf8Reads (ByteString.literal l) cs := by
    show Utf8Reads (ByteString.literal ((bs.drop lo).take (to - lo)).toList) cs
    rw [ByteString.literal_toList]
    exact decodeBodyFrom_reads bs to (to - lo) lo cs hdec
  have hbn : bodyNonchar bs lo to =
      (if (twScanFrom L 0 false 0).nonchar then
        some (lo + (twScanFrom L 0 false 0).nc) else none) := rfl
  have hscan : (twScanFrom L 0 false 0).nonchar = false ↔
      ∀ c ∈ cs, IsNoncharacter c = false := by
    constructor
    · intro hf c hc
      by_cases ht : IsNoncharacter c = true
      · have htrue0 : (twScanFrom ((ByteString.literal l).toList.map UInt8.toNat) 0 false 0).nonchar = true :=
          twScanFrom_utf8Reads_ex 0 hreads ⟨c, hc, ht⟩
        rw [ByteString.toList_literal] at htrue0
        rw [hf] at htrue0
        exact absurd htrue0 (by decide)
      · cases hh : IsNoncharacter c <;> simp_all
    · intro hall
      have h0 : (twScanFrom ((ByteString.literal l).toList.map UInt8.toNat) 0 false 0).nonchar = false :=
        twScanFrom_utf8Reads_allfalse 0 hreads hall
      rwa [ByteString.toList_literal] at h0
  constructor
  · rw [hbn]
    by_cases hsc : (twScanFrom L 0 false 0).nonchar = true
    · rw [if_pos hsc]
      constructor
      · intro h
        exact absurd h (by simp)
      · intro hall
        have hf := hscan.mpr hall
        rw [hsc] at hf
        exact absurd hf (by decide)
    · have hf : (twScanFrom L 0 false 0).nonchar = false := by
        cases hh : (twScanFrom L 0 false 0).nonchar <;> simp_all
      rw [if_neg hsc]
      constructor
      · intro _
        exact hscan.mp hf
      · intro _
        rfl
  · intro hsome
    rw [hbn] at hsome
    by_cases hsc : (twScanFrom L 0 false 0).nonchar = true
    · rw [if_pos hsc] at hsome
      have hk : k = lo + (twScanFrom L 0 false 0).nc := (Option.some.inj hsome).symm
      subst hk
      have hnc_bound : (twScanFrom L 0 false 0).nc < L.length := by
        have hb := (twScanFrom_bounds L 0 false 0 (by simp)).1 hsc
        simpa using hb
      have hLlen : L.length = l.length := by simp [L]
      have htake : l.length ≤ to - lo := by
        have h1 : l.length = ((bs.drop lo).take (to - lo)).length := ByteString.toList_length _
        have h2 : ((bs.drop lo).take (to - lo)).length =
            min (to - lo) (bs.drop lo).length := ByteString.length_take _ _
        omega
      omega
    · rw [if_neg hsc] at hsome
      simp at hsome

/-! ## Witnesses for the body policy scan -/

example : decodeBody (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 1 4 = some [0xFDD0] := by
  decide +kernel

example : bodyNonchar (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 1 4 = some 1 := by
  decide +kernel

-- The contract at the noncharacter body: the "none" side is false, and the
-- found offset is inside `[lo, to)`.
example : (bodyNonchar (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 1 4 = none ↔
    ∀ c ∈ [0xFDD0], IsNoncharacter c = false) :=
  (bodyNonchar_spec_holds (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 1 4 [0xFDD0] 1
    (by decide +kernel)).1

example : 1 ≤ 1 ∧ (1 : Nat) < 4 :=
  (bodyNonchar_spec_holds (ByteString.literal [0x22, 0xEF, 0xB7, 0x90, 0x22]) 1 4 [0xFDD0] 1
    (by decide +kernel)).2 (by decide +kernel)

-- A body without noncharacters: the scan reports none and every code point is
-- an ordinary character.
example : decodeBody (ByteString.literal [0x22, 0x61, 0xC3, 0xA9, 0x22]) 1 4 = some [0x61, 0xE9] := by
  decide +kernel

example : bodyNonchar (ByteString.literal [0x22, 0x61, 0xC3, 0xA9, 0x22]) 1 4 = none := by
  decide +kernel

example : (bodyNonchar (ByteString.literal [0x22, 0x61, 0xC3, 0xA9, 0x22]) 1 4 = none ↔
    ∀ c ∈ [0x61, 0xE9], IsNoncharacter c = false) :=
  (bodyNonchar_spec_holds (ByteString.literal [0x22, 0x61, 0xC3, 0xA9, 0x22]) 1 4 [0x61, 0xE9] 0
    (by decide +kernel)).1

#print axioms list_drop_one_cons_nat
#print axioms twScanFrom_utf8Char_advance
#print axioms twScanFrom_utf8Char_detect
#print axioms twScanFrom_utf8Reads_allfalse
#print axioms twScanFrom_utf8Reads_ex
#print axioms bodyNonchar_spec_holds

end Zjson.ParserProof.ModelFused
