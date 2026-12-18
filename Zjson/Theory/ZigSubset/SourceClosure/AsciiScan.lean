/-
Source denotation of the shipped `isAscii` slice
(`python/src/zigolean_fused_ext.zig:991-1004`): complete 32-byte vector blocks
are ORed lane-wise and reduced with `@reduce(.Or, acc)`, and the remaining tail
is checked byte by byte.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Theory.ZigSubset.SourceClosure.ReduceOr

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

def isAsciiByte (b : UInt8) : Bool :=
  decide (b.toNat < 0x80)

def isAsciiRange (pbytes : Nat → UInt8) (start len : Nat) : Bool :=
  (List.range len).all (fun j => isAsciiByte (pbytes (start + j)))

/-- All bytes of the `n`-byte document are below `0x80`. -/
def isAsciiModel (pbytes : Nat → UInt8) (n : Nat) : Bool :=
  isAsciiRange pbytes 0 n

def isAsciiAlloc (pbytes : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n
    bytes := fun j => if j < n then pbytes j else 0
    init := fun j => decide (j < n) }

def isAsciiPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

def isAsciiStartHeap (pbytes : Nat → UInt8) (n : Nat) : Heap :=
  Heap.empty.setAlloc 0 (isAsciiAlloc pbytes n)

def isAsciiStartState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { initialState with heap := isAsciiStartHeap pbytes n }

def isAsciiPVal : Val := .manyPtr isAsciiPtr Ty.u8
def isAsciiNVal (n : Nat) : Val := .scalar (.int false 64 n)

/-! ## Bit and range characterizations -/

private theorem and_two_pow_eq_if (bits k : Nat) :
    bits &&& 2 ^ k = if bits.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hb : bits.testBit k = true
  · by_cases hik : i = k
    · subst hik
      simp [Nat.testBit_and, hb]
    · have hki : k ≠ i := Ne.symm hik
      simp [Nat.testBit_and, hb, hki]
  · have hb' : bits.testBit k = false := by
      cases h : bits.testBit k <;> simp_all
    by_cases hik : i = k
    · subst hik
      simp [Nat.testBit_and, hb']
    · have hki : k ≠ i := Ne.symm hik
      simp [Nat.testBit_and, hb', hki]

private theorem div2_seven (n : Nat) :
    n / 2 / 2 / 2 / 2 / 2 / 2 / 2 = n / 128 := by
  repeat rw [Nat.div_div_eq_div_mul]

private theorem testBit7_eq (n : Nat) :
    n.testBit 7 = decide (n / 128 % 2 = 1) := by
  rw [show (7 : Nat) = 6 + 1 from rfl, Nat.testBit_succ]
  rw [show (6 : Nat) = 5 + 1 from rfl, Nat.testBit_succ]
  rw [show (5 : Nat) = 4 + 1 from rfl, Nat.testBit_succ]
  rw [show (4 : Nat) = 3 + 1 from rfl, Nat.testBit_succ]
  rw [show (3 : Nat) = 2 + 1 from rfl, Nat.testBit_succ]
  rw [show (2 : Nat) = 1 + 1 from rfl, Nat.testBit_succ]
  rw [show (1 : Nat) = 0 + 1 from rfl, Nat.testBit_succ]
  rw [div2_seven]
  simp only [Nat.testBit]
  by_cases h : (n / 128) % 2 = 1 <;> simp [h]

private theorem and_0x80_eq_zero_iff (n : Nat) (hn : n < 2 ^ 8) :
    n &&& 0x80 = 0 ↔ n < 0x80 := by
  have h2 : (0x80 : Nat) = 2 ^ 7 := by decide
  rw [h2, and_two_pow_eq_if n 7]
  by_cases hlt : n < 0x80
  · have htb : n.testBit 7 = false := by
      rw [testBit7_eq]
      have hprop : ¬ (n / 128 % 2 = 1) := by omega
      simp [hprop]
    simp [htb, hlt]
  · have htb : n.testBit 7 = true := by
      rw [testBit7_eq]
      have hprop : n / 128 % 2 = 1 := by omega
      simp [hprop]
    simp [htb, hlt]

private theorem and_0x80_ne_zero_iff (n : Nat) (hn : n < 2 ^ 8) :
    n &&& 0x80 ≠ 0 ↔ ¬ n < 0x80 := by
  constructor
  · intro h hlt
    exact h ((and_0x80_eq_zero_iff n hn).mpr hlt)
  · intro h heq
    exact h ((and_0x80_eq_zero_iff n hn).mp heq)

private theorem lt_0x80_iff_testBit7_false (n : Nat) (hn : n < 2 ^ 8) :
    n < 0x80 ↔ n.testBit 7 = false := by
  have h1 := and_0x80_eq_zero_iff n hn
  have h2 : n &&& 0x80 = 0 ↔ n.testBit 7 = false := by
    rw [(show (0x80 : Nat) = 2 ^ 7 by decide), and_two_pow_eq_if n 7]
    by_cases ht : n.testBit 7 <;> simp [ht]
  exact h1.symm.trans h2

private theorem or_lt_0x80_iff (x y : Nat) (hx : x < 2 ^ 8)
    (hy : y < 2 ^ 8) :
    (x ||| y) < 0x80 ↔ x < 0x80 ∧ y < 0x80 := by
  have hor : x ||| y < 2 ^ 8 := Nat.or_lt_two_pow hx hy
  constructor
  · intro h
    have ht : (x ||| y).testBit 7 = false :=
      (lt_0x80_iff_testBit7_false (x ||| y) hor).mp h
    rw [Nat.testBit_or] at ht
    constructor
    · rw [lt_0x80_iff_testBit7_false x hx]
      cases hx7 : x.testBit 7 <;> cases hy7 : y.testBit 7 <;>
        simp [hx7, hy7] at ht ⊢
    · rw [lt_0x80_iff_testBit7_false y hy]
      cases hx7 : x.testBit 7 <;> cases hy7 : y.testBit 7 <;>
        simp [hx7, hy7] at ht ⊢
  · rintro ⟨hx128, hy128⟩
    have htx : x.testBit 7 = false :=
      (lt_0x80_iff_testBit7_false x hx).mp hx128
    have hty : y.testBit 7 = false :=
      (lt_0x80_iff_testBit7_false y hy).mp hy128
    rw [lt_0x80_iff_testBit7_false (x ||| y) hor, Nat.testBit_or, htx, hty]
    rfl

private theorem list_all_congr {α : Type} (l : List α) {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (by simp)
      have htail : ∀ y ∈ xs, f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      simp [hx, ih htail]

private theorem isAsciiRange_add (pbytes : Nat → UInt8) (start a b : Nat) :
    isAsciiRange pbytes start (a + b) =
      (isAsciiRange pbytes start a &&
        isAsciiRange pbytes (start + a) b) := by
  unfold isAsciiRange
  rw [List.range_add, List.all_append]
  simp only [List.all_map, Function.comp_def]
  congr 1
  apply list_all_congr
  intro x hx
  have hidx : start + (a + x) = start + a + x := by omega
  rw [hidx]

private theorem isAsciiRange_one (pbytes : Nat → UInt8) (i : Nat) :
    isAsciiRange pbytes i 1 = isAsciiByte (pbytes i) := by
  unfold isAsciiRange
  simp

private theorem blockRangeAscii_iff (pbytes : Nat → UInt8) (t : Nat) :
    isAsciiRange pbytes (32 * t) 32 = true ↔
      ∀ j < 32, (pbytes (32 * t + j)).toNat < 0x80 := by
  unfold isAsciiRange
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hmem : j ∈ List.range 32 := List.mem_range.mpr hj
    have hb := h j hmem
    simpa [isAsciiByte] using hb
  · intro h j hj
    have hj' := List.mem_range.mp hj
    have hb := h j hj'
    simpa [isAsciiByte] using hb

private theorem allBlocksAscii_iff (pbytes : Nat → UInt8) (b : Nat) :
    isAsciiRange pbytes 0 (32 * b) = true ↔
      ∀ t < b, ∀ j < 32, (pbytes (32 * t + j)).toNat < 0x80 := by
  induction b with
  | zero => simp [isAsciiRange]
  | succ b ih =>
      rw [show 32 * (b + 1) = 32 * b + 32 by omega, isAsciiRange_add]
      simp only [Bool.and_eq_true, Nat.zero_add]
      rw [ih, blockRangeAscii_iff pbytes b]
      constructor
      · rintro ⟨h1, h2⟩ t ht j hj
        by_cases htb : t < b
        · exact h1 t htb j hj
        · have ht' : t = b := by omega
          subst ht'
          exact h2 j hj
      · intro h
        constructor
        · intro t ht j hj
          exact h t (by omega) j hj
        · intro j hj
          exact h b (by omega) j hj

/-! ## Accumulator lanes and OR reduction -/

private def laneOr (pbytes : Nat → UInt8) : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, j => laneOr pbytes b j ||| (pbytes (32 * b + j)).toNat

private theorem laneOr_lt (pbytes : Nat → UInt8) (b j : Nat) :
    laneOr pbytes b j < 2 ^ 8 := by
  induction b with
  | zero => simp [laneOr]
  | succ b ih =>
      simp only [laneOr]
      exact Nat.or_lt_two_pow ih (pbytes (32 * b + j)).toNat_lt

private theorem laneOr_lt_0x80_iff (pbytes : Nat → UInt8) (b j : Nat) :
    laneOr pbytes b j < 0x80 ↔
      ∀ t < b, (pbytes (32 * t + j)).toNat < 0x80 := by
  induction b with
  | zero => simp [laneOr]
  | succ b ih =>
      rw [show laneOr pbytes (b + 1) j =
        (laneOr pbytes b j ||| (pbytes (32 * b + j)).toNat) by rfl]
      rw [or_lt_0x80_iff _ _ (laneOr_lt pbytes b j)
        (pbytes (32 * b + j)).toNat_lt, ih]
      constructor
      · rintro ⟨hprev, hbyte⟩ t ht
        by_cases htb : t < b
        · exact hprev t htb
        · have ht' : t = b := by omega
          subst ht'
          exact hbyte
      · intro h
        constructor
        · intro t ht; exact h t (by omega)
        · exact h b (by omega)

private theorem laneAscii_iff (pbytes : Nat → UInt8) (b : Nat) :
    (∀ j < 32, laneOr pbytes b j < 0x80) ↔
      ∀ t < b, ∀ j < 32, (pbytes (32 * t + j)).toNat < 0x80 := by
  constructor
  · intro h t ht j hj
    exact (laneOr_lt_0x80_iff pbytes b j).mp (h j hj) t ht
  · intro h j hj
    apply (laneOr_lt_0x80_iff pbytes b j).mpr
    intro t ht
    exact h t ht j hj

private theorem laneAscii_iff_range (pbytes : Nat → UInt8) (b : Nat) :
    (∀ j < 32, laneOr pbytes b j < 0x80) ↔
      isAsciiRange pbytes 0 (32 * b) = true :=
  (laneAscii_iff pbytes b).trans (allBlocksAscii_iff pbytes b).symm

private def ascVal (pbytes : Nat → UInt8) (b : Nat) : Val :=
  .vector Ty.u8 ((List.range 32).map fun j =>
    .scalar (.int false 8 (laneOr pbytes b j)))

private def initAccVal : Val :=
  .vector Ty.u8 (List.replicate 32 (.scalar (.int false 8 0)))

private theorem replicate_eq_map_range_val (n : Nat) (a : Val) :
    List.replicate n a = (List.range n).map (fun _ => a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.replicate_succ, ih]

private theorem ascVal_zero (pbytes : Nat → UInt8) :
    ascVal pbytes 0 = initAccVal := by
  simp [ascVal, initAccVal, laneOr, replicate_eq_map_range_val]

private theorem vectorOrNat_map_u8_high (n : Nat) (g : Nat → Nat)
    (hg : ∀ j < n, g j < 2 ^ 8) :
    ∃ m,
      vectorOrNat 8 ((List.range n).map fun j =>
        Val.scalar (.int false 8 (g j))) = some m ∧
      (m < 0x80 ↔ ∀ j < n, g j < 0x80) := by
  induction n generalizing g with
  | zero =>
      refine ⟨0, rfl, ?_⟩
      simp
  | succ k ih =>
      have hmap : (List.range (k + 1)).map
          (fun j => Val.scalar (.int false 8 (g j))) =
          Val.scalar (.int false 8 (g 0)) ::
            (List.range k).map
              (fun j => Val.scalar (.int false 8 (g (j + 1)))) := by
        rw [List.range_succ_eq_map]
        simp [List.map_map, Function.comp_def]
      have hg' : ∀ j < k, g (j + 1) < 2 ^ 8 := by
        intro j hj
        exact hg (j + 1) (by omega)
      rcases ih (fun j => g (j + 1)) hg' with ⟨m', hm', hhigh'⟩
      have hg0 : g 0 < 2 ^ 8 := hg 0 (by omega)
      have hm'lt : m' < 2 ^ 8 := vectorOrNat_lt 8 _ m' hm'
      refine ⟨g 0 ||| m', ?_, ?_⟩
      · rw [hmap]
        simp only [vectorOrNat]
        rw [if_pos ⟨trivial, hg0⟩, hm']
      · rw [or_lt_0x80_iff (g 0) m' hg0 hm'lt, hhigh']
        constructor
        · rintro ⟨h0, hrest⟩ j hj
          cases j with
          | zero => exact h0
          | succ j => exact hrest j (by omega)
        · intro h
          exact ⟨h 0 (by omega), fun j hj => h (j + 1) (by omega)⟩

private theorem vectorOrNat_ascVal_high (pbytes : Nat → UInt8) (b : Nat) :
    ∃ m,
      vectorOrNat 8
        ((List.range 32).map fun j =>
          Val.scalar (.int false 8 (laneOr pbytes b j))) = some m ∧
      (m < 0x80 ↔ isAsciiRange pbytes 0 (32 * b) = true) := by
  rcases vectorOrNat_map_u8_high 32 (laneOr pbytes b)
      (fun j _ => laneOr_lt pbytes b j) with ⟨m, hm, hhigh⟩
  exact ⟨m, hm, hhigh.trans (laneAscii_iff_range pbytes b)⟩

private theorem highBool_eq_not_range (m : Nat)
    (pbytes : Nat → UInt8) (b : Nat) (hm : m < 2 ^ 8)
    (hiff : m < 0x80 ↔ isAsciiRange pbytes 0 (32 * b) = true) :
    decide ((m &&& 0x80) ≠ 0) =
      !(isAsciiRange pbytes 0 (32 * b)) := by
  by_cases hr : isAsciiRange pbytes 0 (32 * b) = true
  · have hm128 : m < 0x80 := hiff.mpr hr
    have hz := (and_0x80_eq_zero_iff m hm).mpr hm128
    simp [hz, hr]
  · have hnot : ¬ m < 0x80 := fun h => hr (hiff.mp h)
    have hnz := (and_0x80_ne_zero_iff m hm).mpr hnot
    simp [hnz, hr]

private theorem byteHighBool_eq_not_ascii (b : UInt8) :
    decide ((b.toNat &&& 0x80) ≠ 0) = !(isAsciiByte b) := by
  unfold isAsciiByte
  by_cases hb : b.toNat < 0x80
  · have hz := (and_0x80_eq_zero_iff b.toNat b.toNat_lt).mpr hb
    simp [hz, hb]
  · have hnz := (and_0x80_ne_zero_iff b.toNat b.toNat_lt).mpr hb
    simp [hnz, hb]

/-! ## Concrete starting state, environment and pointer facts -/

private abbrev s100 : Span := ⟨0, 100⟩

private def ascPtrAt (off : Nat) : PtrDesc :=
  { alloc := 0, offset := off, elem := .u8, isConst := true, many := true }

private def ascVecPtr (off : Nat) : PtrDesc :=
  { alloc := 0, offset := off, elem := .u8, isConst := true, many := false }

private def ascHeap (pbytes : Nat → UInt8) (n : Nat) : Heap :=
  isAsciiStartHeap pbytes n

private def ascParams (n : Nat) : Env :=
  [⟨0, isAsciiPVal, .const⟩, ⟨1, isAsciiNVal n, .const⟩]

private def ascEnv (n : Nat) (extra : Env) (i : Nat) (acc : Val) : Env :=
  extra ++ ⟨3, acc, .var⟩ ::
    ⟨2, .scalar (.int false 64 i), .var⟩ :: ascParams n

private def ascState (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i : Nat) (acc : Val) : State :=
  { initialState with heap := ascHeap pbytes n, env := ascEnv n extra i acc }

private def ascEntryState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { isAsciiStartState pbytes n with env := ascParams n, defers := [] }

private def ascExtraOk (extra : Env) : Prop :=
  Env.lookup extra 0 = none ∧ Env.lookup extra 1 = none ∧
    Env.lookup extra 2 = none ∧ Env.lookup extra 3 = none

private theorem lookup_append (a b : Env) (x : LocalId) :
    Env.lookup (a ++ b) x =
      match Env.lookup a x with
      | some v => some v
      | none => Env.lookup b x := by
  induction a with
  | nil => simp [Env.lookup]
  | cons h t ih =>
      simp only [List.cons_append, Env.lookup]
      by_cases hx : h.id = x
      · simp [hx]
      · simp [hx, ih]

private theorem ascExtraOk_cons {id : LocalId} {v : Val} {m : Mutability}
    {extra : Env} (h : ascExtraOk extra)
    (h0 : id ≠ 0) (h1 : id ≠ 1) (h2 : id ≠ 2) (h3 : id ≠ 3) :
    ascExtraOk (⟨id, v, m⟩ :: extra) := by
  obtain ⟨h0', h1', h2', h3'⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Env.lookup, *]

private theorem ascEnv_lookup0 (n : Nat) (extra : Env) (i : Nat)
    (acc : Val) (h : ascExtraOk extra) :
    Env.lookup (ascEnv n extra i acc) 0 =
      some ⟨0, isAsciiPVal, .const⟩ := by
  obtain ⟨h0, _, _, _⟩ := h
  simp [ascEnv, lookup_append, h0, ascParams, Env.lookup]

private theorem ascEnv_lookup1 (n : Nat) (extra : Env) (i : Nat)
    (acc : Val) (h : ascExtraOk extra) :
    Env.lookup (ascEnv n extra i acc) 1 =
      some ⟨1, isAsciiNVal n, .const⟩ := by
  obtain ⟨_, h1, _, _⟩ := h
  simp [ascEnv, lookup_append, h1, ascParams, Env.lookup]

private theorem ascEnv_lookup2 (n : Nat) (extra : Env) (i : Nat)
    (acc : Val) (h : ascExtraOk extra) :
    Env.lookup (ascEnv n extra i acc) 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
  obtain ⟨_, _, h2, _⟩ := h
  simp [ascEnv, lookup_append, h2, ascParams, Env.lookup]

private theorem ascEnv_lookup3 (n : Nat) (extra : Env) (i : Nat)
    (acc : Val) (h : ascExtraOk extra) :
    Env.lookup (ascEnv n extra i acc) 3 =
      some ⟨3, acc, .var⟩ := by
  obtain ⟨_, _, _, h3⟩ := h
  simp [ascEnv, lookup_append, h3, Env.lookup]

private theorem env_assign_append (a b : Env) (x : LocalId) (v : Val)
    (h : Env.lookup a x = none) :
    Env.assign? (a ++ b) x v =
      match Env.assign? b x v with
      | .ok b' => .ok (a ++ b')
      | .error e => .error e := by
  induction a with
  | nil =>
      simp only [List.nil_append]
      cases Env.assign? b x v <;> rfl
  | cons hd tl ih =>
      have hne : hd.id ≠ x := by
        intro heq
        simp [Env.lookup, heq] at h
      have htl : Env.lookup tl x = none := by
        simpa [Env.lookup, hne] using h
      rw [List.cons_append, Env.assign?, if_neg hne]
      rw [ih htl]
      cases Env.assign? b x v with
      | ok bs' => simp
      | error e => simp

private theorem ascEnv_assign2 (n : Nat) (extra : Env) (i j : Nat)
    (acc : Val) (h : ascExtraOk extra) :
    Env.assign? (ascEnv n extra i acc) 2 (.scalar (.int false 64 j)) =
      .ok (ascEnv n extra j acc) := by
  obtain ⟨_, _, h2, _⟩ := h
  have hbase :
      Env.assign? (ascEnv n extra i acc) 2
          (.scalar (.int false 64 j)) =
        match Env.assign?
            (⟨3, acc, .var⟩ ::
              ⟨2, .scalar (.int false 64 i), .var⟩ :: ascParams n) 2
            (.scalar (.int false 64 j)) with
        | .ok b' => .ok (extra ++ b')
        | .error e => .error e := by
    unfold ascEnv
    exact env_assign_append extra
      (⟨3, acc, .var⟩ ::
        ⟨2, .scalar (.int false 64 i), .var⟩ :: ascParams n) 2
      (.scalar (.int false 64 j)) h2
  rw [hbase]
  simp [ascEnv, ascParams, Env.assign?]

private theorem ascEnv_assign3 (n : Nat) (extra : Env) (i : Nat)
    (acc acc' : Val) (h : ascExtraOk extra) :
    Env.assign? (ascEnv n extra i acc) 3 acc' =
      .ok (ascEnv n extra i acc') := by
  obtain ⟨_, _, _, h3⟩ := h
  have hbase :
      Env.assign? (ascEnv n extra i acc) 3 acc' =
        match Env.assign?
            (⟨3, acc, .var⟩ ::
              ⟨2, .scalar (.int false 64 i), .var⟩ :: ascParams n) 3 acc' with
        | .ok b' => .ok (extra ++ b')
        | .error e => .error e := by
    unfold ascEnv
    exact env_assign_append extra
      (⟨3, acc, .var⟩ ::
        ⟨2, .scalar (.int false 64 i), .var⟩ :: ascParams n) 3 acc' h3
  rw [hbase]
  simp [ascEnv, ascParams, Env.assign?]

private theorem ascEnv_lookup_front4 (n : Nat) (extra : Env) (i : Nat)
    (acc v : Val) :
    Env.lookup (ascEnv n (⟨4, v, .const⟩ :: extra) i acc) 4 =
      some ⟨4, v, .const⟩ := by
  simp [ascEnv, lookup_append, Env.lookup]

private theorem ascEnv_lookup_front5 (n : Nat) (extra : Env) (i : Nat)
    (acc v : Val) :
    Env.lookup (ascEnv n (⟨5, v, .const⟩ :: extra) i acc) 5 =
      some ⟨5, v, .const⟩ := by
  simp [ascEnv, lookup_append, Env.lookup]

private theorem ascHeap_lookup (pbytes : Nat → UInt8) (n : Nat) :
    (ascHeap pbytes n).lookup 0 = some (isAsciiAlloc pbytes n) := by
  simp [ascHeap, isAsciiStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private def ascLanes (pbytes : Nat → UInt8) (off : Nat) : List Val :=
  (List.range 32).map fun j =>
    .scalar (.int false 8 (pbytes (off + j)).toNat)

private theorem ascReadByte (pbytes : Nat → UInt8) (n : Nat) (off k : Nat)
    (hk : off + k < n) :
    Ptr.read? (ascVecPtr off) (ascHeap pbytes n) k =
      .ok (pbytes (off + k)).toNat := by
  have hlook := ascHeap_lookup pbytes n
  have hun : Ptr.uninit? (isAsciiAlloc pbytes n) (off + k) 1 = none := by
    have hlt : off + k < n := hk
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, isAsciiAlloc, hlt]
  have hfault : Ptr.readFault? (ascVecPtr off) (ascHeap pbytes n) k = none := by
    unfold Ptr.readFault?
    simp only [ascVecPtr, hlook, Core.Ty.bytes_u8, Nat.mul_one]
    have hb : decide (off + k + 1 ≤ (isAsciiAlloc pbytes n).extent) = true := by
      have hle : off + k + 1 ≤ n := by omega
      simp [isAsciiAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (isAsciiAlloc pbytes n) (off + k) 1 =
      (pbytes (off + k)).toNat := by
    have hlt : off + k < n := hk
    simp [Ptr.bytesNat, isAsciiAlloc, hlt]
  unfold Ptr.read?
  rw [hfault]
  simp [hlook, ascVecPtr, hbytes]

private theorem readVecU8Aux_spec (pbytes : Nat → UInt8) (n off lanes : Nat)
    (hbound : off + lanes ≤ n) :
    ∀ k, k ≤ lanes →
      PtrOps.readVecU8Aux (ascVecPtr off) (ascHeap pbytes n) lanes k =
        .ok ((List.range (lanes - k)).map fun j =>
          .scalar (.int false 8 (pbytes (off + k + j)).toNat)) := by
  have key : ∀ d k, d = lanes - k → k ≤ lanes →
      PtrOps.readVecU8Aux (ascVecPtr off) (ascHeap pbytes n) lanes k =
        .ok ((List.range (lanes - k)).map fun j =>
          .scalar (.int false 8 (pbytes (off + k + j)).toNat)) := by
    intro d
    induction d with
    | zero =>
        intro k hd hk
        have hnot : ¬ k < lanes := by omega
        have hzero : lanes - k = 0 := by omega
        rw [PtrOps.readVecU8Aux.eq_def]
        simp [hnot, hzero]
    | succ d ih =>
        intro k hd hk
        have hklt : k < lanes := by omega
        have hk' : k + 1 ≤ lanes := by omega
        have hd' : d = lanes - (k + 1) := by omega
        rw [PtrOps.readVecU8Aux.eq_def]
        simp only [if_pos hklt]
        rw [ascReadByte pbytes n off k]
        · simp only [Except.ok.injEq]
          rw [ih (k + 1) hd' hk']
          simp only [Except.ok.injEq]
          rw [show lanes - k = (lanes - (k + 1)) + 1 by omega,
            List.range_succ_eq_map]
          simp only [List.map_cons]
          have hhead :
              Val.scalar (.int false 8 (pbytes (off + k)).toNat) =
                Val.scalar (.int false 8 (pbytes (off + k + 0)).toNat) := by
            simp
          rw [hhead]
          congr 1
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro j hj
          have hidx : off + k + (Nat.succ j) = off + (k + 1) + j := by omega
          rw [hidx]
        · omega
  intro k hk
  exact key (lanes - k) k rfl hk

private theorem ascReadVec (pbytes : Nat → UInt8) (n off : Nat)
    (hbound : off + 32 ≤ n) :
    PtrOps.readVec? (ascVecPtr off) 32 Ty.u8 (ascHeap pbytes n) =
      .ok (.vector Ty.u8 (ascLanes pbytes off)) := by
  simp only [PtrOps.readVec?]
  have hbp : ({ ascVecPtr off with elem := Zjson.Core.Ty.u8 } : PtrDesc) =
      ascVecPtr off := rfl
  rw [hbp, readVecU8Aux_spec pbytes n off 32 hbound 0 (by omega)]
  simp [ascLanes]

private theorem evalBin_bitAnd_u8 (a b : Nat) :
    evalBin .bitAnd (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.int false 8 (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem val_int_eq_decide (w x y : Nat) :
    (Val.scalar (.int false w x) == Val.scalar (.int false w y)) =
      decide (x = y) := by
  by_cases h : x = y
  · subst h
    have hrefl : (Val.scalar (.int false w x) == Val.scalar (.int false w x)) = true :=
      Val.eq_refl _
    rw [hrefl]
    simp
  · have hvalne : Val.scalar (.int false w x) ≠ Val.scalar (.int false w y) := by
      intro hq
      injection hq with hsv
      injection hsv with _ _ hxy
      exact h hxy
    have hfalse : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) = false := by
      cases hb : (Val.scalar (.int false w x) == Val.scalar (.int false w y)) with
      | false => rfl
      | true => exact absurd (Val.eq_sound hb) hvalne
    rw [hfalse, decide_eq_false h]

private theorem val_int_ne_decide (w x y : Nat) :
    (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      decide (x ≠ y) := by
  have h : (Val.scalar (.int false w x) != Val.scalar (.int false w y)) =
      !(Val.scalar (.int false w x) == Val.scalar (.int false w y)) := rfl
  rw [h, val_int_eq_decide]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : decide (x = y) = false := decide_eq_false hxy
    have hdn : decide (x ≠ y) = true := decide_eq_true hxy
    rw [hd, hdn]; rfl

private theorem evalBin_ne_u8 (a b : Nat) :
    evalBin .ne (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, val_int_ne_decide]


private theorem evalBin_lt_u64 (a b : Nat) :
    evalBin .lt (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_le_u64 (a b : Nat) :
    evalBin .le (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (a ≤ b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]


/-! ## Program pieces and named expressions -/

private def ascEPExpr : Expr := .local s100 0 (.manyPtr true Ty.u8)
private def ascENExpr : Expr := .local s100 1 Ty.u64
private def ascEIExpr : Expr := .local s100 2 Ty.u64
private def ascEAccExpr : Expr := .local s100 3 (.vector 32 Ty.u8)
private def ascESkip : Stmt := .skip s100
private def ascERetTrue : Stmt := .ret s100 (.boolLit s100 true)
private def ascERetFalse : Stmt := .ret s100 (.boolLit s100 false)
private def ascEIdxUsize : Expr :=
  .cast s100 .ascribe Ty.usize
    (.cast s100 .intCast Ty.usize ascEIExpr)
private def ascEPInit : Expr :=
  .binop s100 (.manyPtr true Ty.u8) .add ascEPExpr ascEIdxUsize
private def ascEVecPtrTy : Ty := .ptr true (.vector 32 Ty.u8)
private def ascEVecExpr : Expr :=
  .deref s100 (.vector 32 Ty.u8)
    (.cast s100 .ascribe ascEVecPtrTy
      (.cast s100 .ptrCast ascEVecPtrTy
        (.local s100 4 (.manyPtr true Ty.u8))))
private def ascEOrRhs : Expr :=
  .binop s100 (.vector 32 Ty.u8) .bitOr ascEAccExpr
    (.local s100 5 (.vector 32 Ty.u8))
private def ascEBlockBody : Stmt :=
  .decl s100 .const 4 (.manyPtr true Ty.u8) ascEPInit
    (.decl s100 .const 5 (.vector 32 Ty.u8) ascEVecExpr
      (.seq s100 (.assign s100 3 ascEOrRhs) ascESkip))
private def ascEAdd32 : Expr :=
  .binop s100 Ty.u64 .add ascEIExpr (.intLit s100 Ty.u64 32)
private def ascECond1 : Expr :=
  .binop s100 .bool .le ascEAdd32 ascENExpr
private def ascECont1 : Stmt :=
  .seq s100 (.assign s100 2 ascEAdd32) ascESkip
private def ascEFullBody1 : Stmt := .seq s100 ascEBlockBody ascECont1
private def ascEWhile1 : Stmt := .while s100 ascECond1 none ascEFullBody1
private def ascEReduceExpr : Expr :=
  .builtin s100 Ty.u8 .reduceOr [ascEAccExpr]
private def ascECondReduce : Expr :=
  .binop s100 .bool .ne
    (.binop s100 Ty.u8 .bitAnd ascEReduceExpr (.intLit s100 Ty.u8 0x80))
    (.intLit s100 Ty.u8 0)
private def ascEIdxDoc : Expr :=
  .index s100 Ty.u8 ascEPExpr (.cast s100 .intCast Ty.usize ascEIExpr)
private def ascECondInner : Expr :=
  .binop s100 .bool .ne
    (.binop s100 Ty.u8 .bitAnd ascEIdxDoc (.intLit s100 Ty.u8 0x80))
    (.intLit s100 Ty.u8 0)
private def ascEInnerIf : Stmt :=
  .seq s100 (.ite s100 ascECondInner ascERetFalse ascESkip) ascESkip
private def ascECond2 : Expr :=
  .binop s100 .bool .lt ascEIExpr ascENExpr
private def ascEAdd1 : Expr :=
  .binop s100 Ty.u64 .add ascEIExpr (.intLit s100 Ty.u64 1)
private def ascECont2 : Stmt :=
  .seq s100 (.assign s100 2 ascEAdd1) ascESkip
private def ascEFullBody2 : Stmt := .seq s100 ascEInnerIf ascECont2
private def ascEWhile2 : Stmt := .while s100 ascECond2 none ascEFullBody2
private def ascERestAfterReduce : Stmt :=
  .seq s100
    (.ite s100 ascECondReduce ascERetFalse ascESkip)
    (.seq s100 ascEWhile2 ascERetTrue)
private def ascEBodyAfterAcc : Stmt :=
  .seq s100 ascEWhile1 ascERestAfterReduce
private def ascBody : Stmt :=
  .decl s100 .var 2 Ty.u64 (.intLit s100 Ty.u64 0)
    (.decl s100 .var 3 (.vector 32 Ty.u8)
      (.builtin s100 (.vector 32 Ty.u8) .splat [.intLit s100 Ty.u8 0])
      ascEBodyAfterAcc)

private theorem isAsciiBody_eq : isAsciiFunc.body = ascBody := rfl

/-! ## Expression evaluation -/

private def ascExprDepth : Expr → Nat
  | .binop _ _ _ a b => 1 + max (ascExprDepth a) (ascExprDepth b)
  | .cast _ _ _ a => 1 + ascExprDepth a
  | .index _ _ a b => 1 + max (ascExprDepth a) (ascExprDepth b)
  | .deref _ _ a => 1 + ascExprDepth a
  | .builtin _ _ _ args =>
      2 + args.foldr (fun a acc => max (ascExprDepth a) acc) 0
  | _ => 1

private def evalAscExpr (p : Program) (st : State) :
    Expr → Option (Val × State)
  | .unitLit _ => some (.scalar .unit, st)
  | .boolLit _ b => some (.scalar (.bool b), st)
  | .intLit _ t n => (Val.ofIntAt? t n).map (fun v => (v, st))
  | .local _ x _ =>
      match Env.lookup st.env x with
      | some b => some (b.val, st)
      | none => none
  | .binop _ _ op a b =>
      match evalAscExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalAscExpr p st1 b with
          | none => none
          | some (vb, st2) =>
              match evalBin op va vb with
              | .ok v => some (v, st2)
              | .error _ => none
  | .cast _ k t a =>
      match evalAscExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalCast k t va with
          | .ok v => some (v, st1)
          | .error _ => none
  | .index _ _ base idx =>
      match evalAscExpr p st base with
      | none => none
      | some (vb, st1) =>
          match evalAscExpr p st1 idx with
          | none => none
          | some (vi, st2) =>
              match evalIndex st2.heap vb vi with
              | .ok v => some (v, st2)
              | .error _ => none
  | .deref _ _ a =>
      match evalAscExpr p st a with
      | none => none
      | some (va, st1) =>
          match va with
          | .singlePtr d elem =>
              match PtrOps.readElem? d elem st1.heap with
              | .ok v => some (v, st1)
              | .error _ => none
          | .manyPtr d elem =>
              match PtrOps.readElem? d elem st1.heap with
              | .ok v => some (v, st1)
              | .error _ => none
          | _ => none
  | .builtin _ ty b args =>
      match b, args with
      | .splat, [a] =>
          match evalAscExpr p st a with
          | none => none
          | some (va, st1) =>
              match ty with
              | .vector n elem =>
                  if va.hasTy elem then
                    some (.vector elem (List.replicate n va), st1)
                  else none
              | _ => none
      | .reduceOr, [a] =>
          match evalAscExpr p st a with
          | none => none
          | some (va, st1) =>
              match ty, va with
              | .int false w, .vector e xs =>
                  if e == ty then
                    match vectorOrNat w xs with
                    | some m => some (.scalar (.int false w m), st1)
                    | none => none
                  else none
              | _, _ => none
      | _, _ => none
  | _ => none

private def evalAscExpr_state_aux (p : Program) (e : Expr) :
    ∀ (st : State) (v : Val) (st' : State),
      evalAscExpr p st e = some (v, st') → st' = st :=
  match e with
  | .unitLit _ => by
      intro st v st' h
      simp only [evalAscExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .boolLit _ _ => by
      intro st v st' h
      simp only [evalAscExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .intLit _ t n => by
      intro st v st' h
      simp only [evalAscExpr] at h
      cases hv : Val.ofIntAt? t n with
      | none => simp [hv] at h
      | some x =>
          simp only [hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .local _ x _ => by
      intro st v st' h
      simp only [evalAscExpr] at h
      cases hl : Env.lookup st.env x with
      | none => simp [hl] at h
      | some b =>
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .binop _ _ op a b => by
      intro st v st' h
      simp only [evalAscExpr] at h
      cases ha : evalAscExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hb : evalAscExpr p st1 b with
          | none => simp [hb] at h
          | some rb =>
              obtain ⟨vb, st2⟩ := rb
              simp only [hb] at h
              cases ho : evalBin op va vb with
              | error f => simp [ho] at h
              | ok v0 =>
                  simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalAscExpr_state_aux p b st1 vb st2 hb).trans
                    (evalAscExpr_state_aux p a st va st1 ha)
  | .cast _ k t a => by
      intro st v st' h
      simp only [evalAscExpr] at h
      cases ha : evalAscExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hc : evalCast k t va with
          | error f => simp [hc] at h
          | ok v0 =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact evalAscExpr_state_aux p a st va st1 ha
  | .index _ _ base idx => by
      intro st v st' h
      simp only [evalAscExpr] at h
      cases hbase : evalAscExpr p st base with
      | none => simp [hbase] at h
      | some rb =>
          obtain ⟨vb, st1⟩ := rb
          simp only [hbase] at h
          cases hidx : evalAscExpr p st1 idx with
          | none => simp [hidx] at h
          | some ri =>
              obtain ⟨vi, st2⟩ := ri
              simp only [hidx] at h
              cases hev : evalIndex st2.heap vb vi with
              | error f => simp [hev] at h
              | ok v0 =>
                  simp only [hev, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalAscExpr_state_aux p idx st1 vi st2 hidx).trans
                    (evalAscExpr_state_aux p base st vb st1 hbase)
  | .deref _ _ a => by
      intro st v st' h
      simp only [evalAscExpr] at h
      cases ha : evalAscExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases va with
          | singlePtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalAscExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalAscExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalAscExpr_state_aux p a st (.singlePtr d elem) st1 ha
          | manyPtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalAscExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalAscExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalAscExpr_state_aux p a st (.manyPtr d elem) st1 ha
          | _ => simp [evalAscExpr, ha] at h
  | .builtin _ ty b args => by
      intro st v st' h
      cases b with
      | splat =>
          cases args with
          | nil => simp [evalAscExpr] at h
          | cons arg rest =>
              cases rest with
              | cons _ _ => simp [evalAscExpr] at h
              | nil =>
                  simp only [evalAscExpr] at h
                  cases ha : evalAscExpr p st arg with
                  | none => simp [ha] at h
                  | some ra =>
                      obtain ⟨va, st1⟩ := ra
                      simp only [ha] at h
                      cases ty with
                      | vector n elem =>
                          by_cases hty : va.hasTy elem = true
                          · simp only [evalAscExpr, ha, hty, if_true,
                              Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨_, rfl⟩ := h
                            exact evalAscExpr_state_aux p arg st va st1 ha
                          · have hty' : va.hasTy elem = false := by
                              cases hh : va.hasTy elem <;> simp_all
                            simp [evalAscExpr, ha, hty'] at h
                      | _ => simp [evalAscExpr, ha] at h
      | reduceOr =>
          cases args with
          | nil => simp [evalAscExpr] at h
          | cons arg rest =>
              cases rest with
              | cons _ _ => simp [evalAscExpr] at h
              | nil =>
                  simp only [evalAscExpr] at h
                  cases ha : evalAscExpr p st arg with
                  | none => simp [ha] at h
                  | some ra =>
                      obtain ⟨va, st1⟩ := ra
                      simp only [ha] at h
                      cases ty with
                      | int s w =>
                          cases s with
                          | true => simp [evalAscExpr, ha] at h
                          | false =>
                              cases va with
                              | vector e xs =>
                                  by_cases heq : (e == .int false w) = true
                                  · cases hv : vectorOrNat w xs with
                                    | none => simp [evalAscExpr, ha, heq, hv] at h
                                    | some m =>
                                        simp only [evalAscExpr, ha, heq, hv,
                                          if_true, Option.some.injEq,
                                          Prod.mk.injEq] at h
                                        obtain ⟨_, rfl⟩ := h
                                        exact evalAscExpr_state_aux p arg st
                                          (.vector e xs) st1 ha
                                  · have heq' : (e == .int false w) = false := by
                                      cases hh : (e == .int false w) <;> simp_all
                                    simp [evalAscExpr, ha, heq'] at h
                              | _ => simp [evalAscExpr, ha] at h
                      | _ => simp [evalAscExpr, ha] at h
      | _ => simp [evalAscExpr] at h
  | .f64Lit _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .strLit _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .errLit _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .nullLit _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .undefinedLit _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .unop _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .len _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .subslice _ _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .field _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .unwrapOpt _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .orelseE _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .catchE _ _ _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .tryE _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .switchE _ _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .ifE _ _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .call _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .callExtern _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .callIndirect _ _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .typeRef _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .structLit _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .arrayLit _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .addrOf _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .comptimeConst _ _ _ => by intro st v st' h; simp [evalAscExpr] at h
  | .tableConst _ _ _ => by intro st v st' h; simp [evalAscExpr] at h

private theorem evalAscExpr_state (p : Program) (st st' : State) (e : Expr) (v : Val)
    (h : evalAscExpr p st e = some (v, st')) : st' = st :=
  evalAscExpr_state_aux p e st v st' h

private theorem runTask_expr_eval (p : Program) (o : ExternOracle) :
    ∀ (fuel : Nat) (e : Expr) (st : State) (v : Val) (st' : State),
      ascExprDepth e ≤ fuel →
      evalAscExpr p st e = some (v, st') →
      runTask p o fuel (.expr st e) = .ev (.ok v st') := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind F ih =>
      intro e st v st' hd he
      cases F with
      | zero =>
          have hpos : 0 < ascExprDepth e := by
            cases e <;> simp [ascExprDepth] <;> omega
          omega
      | succ K =>
          cases e with
          | unitLit s =>
              simp only [evalAscExpr, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
          | boolLit s b =>
              simp only [evalAscExpr, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
          | intLit s t n =>
              simp only [evalAscExpr] at he
              cases hv : Val.ofIntAt? t n with
              | none => simp [hv] at he
              | some x =>
                  simp only [hv, Option.map_some, Option.some.injEq,
                    Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  rw [runTask.eq_def]
                  simp [hv]
          | «local» s x t =>
              simp only [evalAscExpr] at he
              cases hl : Env.lookup st.env x with
              | none => simp [hl] at he
              | some b =>
                  simp only [hl, Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  rw [runTask.eq_def]
                  simp [hl]
          | binop s ty op a b =>
              simp only [ascExprDepth] at hd
              have hmax : max (ascExprDepth a) (ascExprDepth b) ≤ K := by omega
              have hda : ascExprDepth a ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdb : ascExprDepth b ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalAscExpr] at he
              cases ha : evalAscExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases hb : evalAscExpr p st1 b with
                  | none => simp [hb] at he
                  | some rb =>
                      obtain ⟨vb, st2⟩ := rb
                      simp only [hb] at he
                      cases ho : evalBin op va vb with
                      | error f => simp [ho] at he
                      | ok v0 =>
                          simp only [ho, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hst1 : st1 = st := evalAscExpr_state p st st1 a va ha
                          have hst2 : st2 = st1 := evalAscExpr_state p st1 st2 b vb hb
                          subst st1
                          subst st2
                          have hRa := ih K (Nat.lt_succ_self K) a st va st hda ha
                          have hRb := ih K (Nat.lt_succ_self K) b st vb st hdb hb
                          exact runTask_expr_binop p o K st s ty op a b va vb v0
                            hRa hRb ho
          | cast s k t a =>
              simp only [ascExprDepth] at hd
              have hda : ascExprDepth a ≤ K := by omega
              simp only [evalAscExpr] at he
              cases ha : evalAscExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases hc : evalCast k t va with
                  | error f => simp [hc] at he
                  | ok v0 =>
                      simp only [hc, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hRa := ih K (Nat.lt_succ_self K) a st va st1 hda ha
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRa, hc]
          | index s ty base idx =>
              simp only [ascExprDepth] at hd
              have hmax : max (ascExprDepth base) (ascExprDepth idx) ≤ K := by omega
              have hdb : ascExprDepth base ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdi : ascExprDepth idx ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalAscExpr] at he
              cases hb : evalAscExpr p st base with
              | none => simp [hb] at he
              | some rb =>
                  obtain ⟨vb, st1⟩ := rb
                  simp only [hb] at he
                  cases hi : evalAscExpr p st1 idx with
                  | none => simp [hi] at he
                  | some ri =>
                      obtain ⟨vi, st2⟩ := ri
                      simp only [hi] at he
                      cases hev : evalIndex st2.heap vb vi with
                      | error f => simp [hev] at he
                      | ok v0 =>
                          simp only [hev, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hRb := ih K (Nat.lt_succ_self K) base st vb st1 hdb hb
                          have hRi := ih K (Nat.lt_succ_self K) idx st1 vi st2 hdi hi
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRb, hRi, hev]
          | deref s ty a =>
              simp only [ascExprDepth] at hd
              have hda : ascExprDepth a ≤ K := by omega
              simp only [evalAscExpr] at he
              cases ha : evalAscExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases va with
                  | singlePtr d elem =>
                      cases hr : PtrOps.readElem? d elem st1.heap with
                      | error f => simp [hr] at he
                      | ok v0 =>
                          simp only [hr, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hRa := ih K (Nat.lt_succ_self K) a st
                            (.singlePtr d elem) st1 hda ha
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRa, hr,
                            liftAccessExcept]
                  | manyPtr d elem =>
                      cases hr : PtrOps.readElem? d elem st1.heap with
                      | error f => simp [hr] at he
                      | ok v0 =>
                          simp only [hr, Option.some.injEq,
                            Prod.mk.injEq] at he
                          obtain ⟨rfl, rfl⟩ := he
                          have hRa := ih K (Nat.lt_succ_self K) a st
                            (.manyPtr d elem) st1 hda ha
                          rw [runTask.eq_def]
                          simp [evalThen, TaskRes.asEval, hRa, hr,
                            liftAccessExcept]
                  | _ => simp at he
          | builtin s ty b args =>
              cases b with
              | splat =>
                  cases args with
                  | nil => simp [evalAscExpr] at he
                  | cons a rest =>
                      cases rest with
                      | nil =>
                          simp only [evalAscExpr] at he
                          cases K with
                          | zero =>
                              simp [ascExprDepth] at hd
                              omega
                          | succ K' =>
                              have hda : ascExprDepth a ≤ K' := by
                                simp [ascExprDepth] at hd
                                omega
                              cases ha : evalAscExpr p st a with
                              | none => simp [ha] at he
                              | some ra =>
                                  obtain ⟨va, st1⟩ := ra
                                  simp only [ha] at he
                                  cases ty with
                                  | vector n elem =>
                                      by_cases hty : va.hasTy elem = true
                                      · simp only [hty, if_true,
                                          Option.some.injEq,
                                          Prod.mk.injEq] at he
                                        obtain ⟨rfl, rfl⟩ := he
                                        have hrun := ih K' (by omega) a st va st1
                                          hda ha
                                        have hs := runTask_expr_splat p o K' st s
                                          n elem a va st1 hrun hty
                                        simpa [Nat.add_assoc] using hs
                                      · simp [hty] at he
                                  | _ => simp at he
                      | cons _ _ => simp [evalAscExpr] at he
              | reduceOr =>
                  cases args with
                  | nil => simp [evalAscExpr] at he
                  | cons a rest =>
                      cases rest with
                      | nil =>
                          simp only [evalAscExpr] at he
                          cases ha : evalAscExpr p st a with
                          | none => simp [ha] at he
                          | some ra =>
                              obtain ⟨va, st1⟩ := ra
                              simp only [ha] at he
                              cases ty with
                              | int signed w =>
                                  cases signed with
                                  | true => simp [evalAscExpr] at he
                                  | false =>
                                      cases va with
                                      | vector elem xs =>
                                          by_cases hty : (elem == Ty.int false w) = true
                                          · simp only [hty, if_true] at he
                                            cases hm : vectorOrNat w xs with
                                            | none => simp [hm] at he
                                            | some m =>
                                                simp only [hm, Option.some.injEq,
                                                  Prod.mk.injEq] at he
                                                obtain ⟨rfl, rfl⟩ := he
                                                have hda : ascExprDepth a ≤ K := by
                                                  simp [ascExprDepth] at hd
                                                  omega
                                                have helem : elem = Ty.int false w :=
                                                  Ty.eq_sound hty
                                                subst helem
                                                have hRa := ih K (Nat.lt_succ_self K)
                                                  a st (.vector (Ty.int false w) xs)
                                                  st1 hda ha
                                                have hrun :=
                                                  runTask_expr_reduceOr p o K st st1
                                                    s w a xs m hRa hm
                                                simpa using hrun
                                          · simp [hty] at he
                                      | _ => simp at he
                              | _ => simp [evalAscExpr] at he
                      | cons _ _ => simp [evalAscExpr] at he
              | sizeOf => simp [evalAscExpr] at he
              | offsetOf => simp [evalAscExpr] at he
              | memOrder => simp [evalAscExpr] at he
              | atomicLoad _ => simp [evalAscExpr] at he
              | atomicStore _ => simp [evalAscExpr] at he
              | parseIntI32 => simp [evalAscExpr] at he
              | memset => simp [evalAscExpr] at he
              | memcpy => simp [evalAscExpr] at he
              | sliceToEnd => simp [evalAscExpr] at he
              | fieldSlice _ => simp [evalAscExpr] at he
              | max => simp [evalAscExpr] at he
              | min => simp [evalAscExpr] at he
              | ctz => simp [evalAscExpr] at he
              | clz => simp [evalAscExpr] at he
              | intFromBool => simp [evalAscExpr] at he
          | f64Lit s bits => simp [evalAscExpr] at he
          | strLit s str => simp [evalAscExpr] at he
          | errLit s t n => simp [evalAscExpr] at he
          | nullLit s t => simp [evalAscExpr] at he
          | undefinedLit s t => simp [evalAscExpr] at he
          | unop s t op a => simp [evalAscExpr] at he
          | len s a => simp [evalAscExpr] at he
          | subslice s t a lo hi => simp [evalAscExpr] at he
          | field s t a name => simp [evalAscExpr] at he
          | unwrapOpt s t a => simp [evalAscExpr] at he
          | orelseE s t a d => simp [evalAscExpr] at he
          | catchE s t errs a x d => simp [evalAscExpr] at he
          | tryE s t errs a => simp [evalAscExpr] at he
          | switchE s t scrut arms dflt => simp [evalAscExpr] at he
          | call s fid t args => simp [evalAscExpr] at he
          | callExtern s fid t args => simp [evalAscExpr] at he
          | callIndirect s t callee args => simp [evalAscExpr] at he
          | typeRef s ref => simp [evalAscExpr] at he
          | structLit s t fields => simp [evalAscExpr] at he
          | arrayLit s t elems => simp [evalAscExpr] at he
          | addrOf s t a => simp [evalAscExpr] at he
          | comptimeConst s t name => simp [evalAscExpr] at he
          | tableConst s t name => simp [evalAscExpr] at he
          | ifE s t cond thenE elseE => simp [evalAscExpr] at he

private theorem runTask_expr_eval' (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (e : Expr) (v : Val)
    (hf : ascExprDepth e ≤ fuel)
    (he : evalAscExpr p st e = some (v, st)) :
    runTask p o fuel (.expr st e) = .ev (.ok v st) :=
  runTask_expr_eval p o fuel e st v st hf he

/-! ## Expression evaluation helper lemmas -/

private theorem evalAsc_local (p : Program) (st : State) (x : LocalId) (ty : Ty)
    (b : Binding) (h : Env.lookup st.env x = some b) :
    evalAscExpr p st (.local s100 x ty) = some (b.val, st) := by
  simp [evalAscExpr, h]

private theorem evalAsc_intLit (p : Program) (st : State) (ty : Ty) (n : Nat)
    (v : Val) (hv : Val.ofIntAt? ty n = some v) :
    evalAscExpr p st (.intLit s100 ty n) = some (v, st) := by
  simp [evalAscExpr, hv]


private theorem evalAsc_cast (p : Program) (st : State) (k : CastKind)
    (ty : Ty) (a : Expr) (va v : Val) (st1 : State)
    (ha : evalAscExpr p st a = some (va, st1))
    (hc : evalCast k ty va = .ok v) :
    evalAscExpr p st (.cast s100 k ty a) = some (v, st1) := by
  simp [evalAscExpr, ha, hc]

private theorem evalAsc_binop (p : Program) (st : State) (ty : Ty) (op : BinOp)
    (a b : Expr) (va vb v : Val) (st1 st2 : State)
    (ha : evalAscExpr p st a = some (va, st1))
    (hb : evalAscExpr p st1 b = some (vb, st2))
    (ho : evalBin op va vb = .ok v) :
    evalAscExpr p st (.binop s100 ty op a b) = some (v, st2) := by
  simp [evalAscExpr, ha, hb, ho]

private theorem evalAsc_deref (p : Program) (st : State) (ty : Ty)
    (a : Expr) (va v : Val) (st1 : State)
    (ha : evalAscExpr p st a = some (va, st1))
    (hr : (match va with
      | .singlePtr d elem =>
          match PtrOps.readElem? d elem st1.heap with
          | .ok x => some x
          | .error _ => none
      | .manyPtr d elem =>
          match PtrOps.readElem? d elem st1.heap with
          | .ok x => some x
          | .error _ => none
      | _ => none) = some v) :
    evalAscExpr p st (.deref s100 ty a) = some (v, st1) := by
  cases va with
  | singlePtr d elem =>
      cases hr' : PtrOps.readElem? d elem st1.heap with
      | error f => simp [hr'] at hr
      | ok v' =>
          simp [hr'] at hr
          subst hr
          simp [evalAscExpr, ha, hr']
  | manyPtr d elem =>
      cases hr' : PtrOps.readElem? d elem st1.heap with
      | error f => simp [hr'] at hr
      | ok v' =>
          simp [hr'] at hr
          subst hr
          simp [evalAscExpr, ha, hr']
  | _ => simp at hr

private theorem evalAsc_splat (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 8) :
    evalAscExpr p st
        (.builtin s100 (.vector 32 Ty.u8) .splat
          [.intLit s100 Ty.u8 b]) =
      some (.vector Ty.u8 (List.replicate 32 (.scalar (.int false 8 b))), st) := by
  have hval : Val.ofIntAt? Ty.u8 b = some (.scalar (.int false 8 b)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hb]
  have hty : (Val.scalar (.int false 8 b)).hasTy Ty.u8 = true := by
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  simp [evalAscExpr, hval, hty]

private theorem evalAsc_index (p : Program) (st : State) (ty : Ty)
    (base idx : Expr) (vb vi v : Val) (st1 st2 : State)
    (hb : evalAscExpr p st base = some (vb, st1))
    (hi : evalAscExpr p st1 idx = some (vi, st2))
    (hev : evalIndex st2.heap vb vi = .ok v) :
    evalAscExpr p st (.index s100 ty base idx) = some (v, st2) := by
  simp [evalAscExpr, hb, hi, hev]

/-! ## More expression and pointer lemmas -/

private theorem zip_map_range (n : Nat) (f g : Nat → Val) :
    ((List.range n).map f).zip ((List.range n).map g) =
      (List.range n).map (fun i => (f i, g i)) := by
  induction n generalizing f g with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def,
        ih (fun i => f (Nat.succ i)) (fun i => g (Nat.succ i))]

private theorem mapM_range_map (n : Nat) (q : Nat → Val × Val)
    (h : Val × Val → Option Val) (out : Nat → Val)
    (hh : ∀ i < n, h (q i) = some (out i)) :
    ((List.range n).map q).mapM h = some ((List.range n).map out) := by
  induction n generalizing q out with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      rw [List.map_cons]
      have htailMap : ((List.range k).map Nat.succ).map q =
          (List.range k).map (fun i => q (Nat.succ i)) := by
        rw [List.map_map]
        rfl
      rw [htailMap]
      have h0 := hh 0 (by omega)
      have htail : ∀ i < k,
          h (q (Nat.succ i)) = some (out (Nat.succ i)) := by
        intro i hi
        exact hh (Nat.succ i) (by omega)
      have ih' := ih (fun i => q (Nat.succ i))
        (fun i => out (Nat.succ i)) htail
      simp only [List.mapM_cons, List.map_cons, h0, ih', Option.bind_some]
      simp

private theorem vectorLaneMap2_bitOr_u8 (n : Nat) (f g : Nat → Nat) :
    vectorLaneMap2 (vectorBitLane .bitOr)
      ((List.range n).map fun i => Val.scalar (.int false 8 (f i)))
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i))) =
    some ((List.range n).map fun i =>
      Val.scalar (.int false 8 (f i ||| g i))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.int false 8 (f i))).length =
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i))).length := by
    simp
  simp only [hlen, if_true]
  rw [zip_map_range n (fun i => Val.scalar (.int false 8 (f i)))
    (fun i => Val.scalar (.int false 8 (g i)))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.int false 8 (f i)),
      Val.scalar (.int false 8 (g i))))
    (fun p => vectorBitLane .bitOr p.1 p.2)
    (fun i => Val.scalar (.int false 8 (f i ||| g i)))
  intro i hi
  simp [vectorBitLane]

private theorem evalCast_intCast_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hi]

private theorem evalCast_ascribe_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .ascribe Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Ty.usize, hi]

private theorem evalCast_ptrCast_vec32 (i : Nat) :
    evalCast .ptrCast (.ptr true (.vector 32 Ty.u8))
        (.manyPtr (ascPtrAt i) Ty.u8) =
      .ok (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8)) := by
  simp [evalCast, Ty.toCoreTy?, ascPtrAt, ascVecPtr]

private theorem evalCast_ascribe_vec32Ptr (i : Nat) :
    evalCast .ascribe (.ptr true (.vector 32 Ty.u8))
        (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8)) =
      .ok (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8)) := by
  have hty : (Ty.vector 32 Ty.u8 == Ty.vector 32 Ty.u8) = true :=
    ty_beq_self (.vector 32 Ty.u8)
  simp [evalCast, ascVecPtr, hty]

private theorem evalBin_add_ptr_many (d : PtrDesc) (e : Ty) (n : Nat)
    (he : e.elemAddOK = true) (hs : e.byteSize? = some d.elem.bytes) :
    evalBin .add (.manyPtr d e) (.scalar (.int false 64 n)) =
      match PtrOps.add? d n with
      | some d' => .ok (.manyPtr d' e)
      | none => .error .overflow := by
  unfold evalBin
  simp [he, hs]
  cases h : PtrOps.add? d n <;> rfl

private theorem add_ascPtr (i : Nat) (hi : i < 2 ^ 64) :
    PtrOps.add? isAsciiPtr i = some (ascPtrAt i) := by
  have hle : i ≤ Zjson.Core.SliceDesc.maxUsize := by
    have hm : Zjson.Core.SliceDesc.maxUsize = 2 ^ 64 - 1 := rfl
    rw [hm]
    omega
  simp [PtrOps.add?, isAsciiPtr, ascPtrAt, hle]

private theorem ascReadVal_u8_index (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) :
    PtrOps.readVal? isAsciiPtr Ty.u8 (ascHeap pbytes n) i =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
  have hlook := ascHeap_lookup pbytes n
  have hptrBytes : isAsciiPtr.elem.bytes = 1 := rfl
  have hsize : Ty.u8.byteSize? = some 1 := rfl
  have hun : Ptr.uninit? (isAsciiAlloc pbytes n) i 1 = none := by
    have hlt : i < n := hi
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, isAsciiAlloc, hlt]
  have hfault : Ptr.readFault? isAsciiPtr (ascHeap pbytes n) i = none := by
    unfold Ptr.readFault?
    simp only [isAsciiPtr, hlook, Core.Ty.bytes_u8, Nat.mul_one, Nat.zero_add]
    have hb : decide (i + 1 ≤ (isAsciiAlloc pbytes n).extent) = true := by
      have hle : i + 1 ≤ n := by omega
      simp [isAsciiAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (isAsciiAlloc pbytes n) i 1 = (pbytes i).toNat := by
    have hlt : i < n := hi
    simp [Ptr.bytesNat, isAsciiAlloc, hlt]
  have hread : Ptr.read? isAsciiPtr (ascHeap pbytes n) i = .ok (pbytes i).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, isAsciiPtr, hbytes]
  have hval : Val.ofIntAt? Ty.u8 (pbytes i).toNat =
      some (.scalar (.int false 8 (pbytes i).toNat)) := by
    have hlt := (pbytes i).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private theorem evalAsc_idxUsize (p : Program) (st : State) (i : Nat)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) :
    evalAscExpr p st ascEIdxUsize = some (.scalar (.int false 64 i), st) := by
  have hloc : evalAscExpr p st ascEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [ascEIExpr] using
      evalAsc_local p st 2 Ty.u64 ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hcast : evalAscExpr p st
      (.cast s100 .intCast Ty.usize ascEIExpr) =
      some (.scalar (.int false 64 i), st) :=
    evalAsc_cast p st .intCast Ty.usize ascEIExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hloc (evalCast_intCast_u64_usize i hi64)
  have hasc := evalAsc_cast p st .ascribe Ty.usize
      (.cast s100 .intCast Ty.usize ascEIExpr)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hcast (evalCast_ascribe_u64_usize i hi64)
  simpa [ascEIdxUsize] using hasc

private theorem evalAsc_pInit (p : Program) (st : State) (i : Nat)
    (h0 : Env.lookup st.env 0 = some ⟨0, isAsciiPVal, .const⟩)
    (h2 : Env.lookup st.env 2 = some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) :
    evalAscExpr p st ascEPInit =
      some (.manyPtr (ascPtrAt i) Ty.u8, st) := by
  have hp : evalAscExpr p st ascEPExpr = some (isAsciiPVal, st) := by
    simpa [ascEPExpr] using
      evalAsc_local p st 0 (.manyPtr true Ty.u8)
        ⟨0, isAsciiPVal, .const⟩ h0
  have hiu := evalAsc_idxUsize p st i h2 hi64
  have haddBin : evalBin .add isAsciiPVal (.scalar (.int false 64 i)) =
      .ok (.manyPtr (ascPtrAt i) Ty.u8) := by
    have h := evalBin_add_ptr_many isAsciiPtr Ty.u8 i (by decide) (by decide)
    rw [add_ascPtr i hi64] at h
    simpa [isAsciiPVal] using h
  have h := evalAsc_binop p st (.manyPtr true Ty.u8) .add
    ascEPExpr ascEIdxUsize
    isAsciiPVal (.scalar (.int false 64 i)) (.manyPtr (ascPtrAt i) Ty.u8)
    st st hp hiu haddBin
  simpa [ascEPInit] using h

private theorem evalAsc_vecExpr (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = ascHeap pbytes n)
    (h4 : Env.lookup st.env 4 =
      some ⟨4, .manyPtr (ascPtrAt i) Ty.u8, .const⟩)
    (hi32 : i + 32 ≤ n) :
    evalAscExpr p st ascEVecExpr =
      some (.vector Ty.u8 (ascLanes pbytes i), st) := by
  have hlocal : evalAscExpr p st (.local s100 4 (.manyPtr true Ty.u8)) =
      some (.manyPtr (ascPtrAt i) Ty.u8, st) := by
    simpa using evalAsc_local p st 4 (.manyPtr true Ty.u8)
      ⟨4, .manyPtr (ascPtrAt i) Ty.u8, .const⟩ h4
  have hcast1 : evalAscExpr p st
      (.cast s100 .ptrCast ascEVecPtrTy
        (.local s100 4 (.manyPtr true Ty.u8))) =
      some (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8), st) :=
    evalAsc_cast p st .ptrCast ascEVecPtrTy
      (.local s100 4 (.manyPtr true Ty.u8))
      (.manyPtr (ascPtrAt i) Ty.u8)
      (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8)) st
      hlocal (evalCast_ptrCast_vec32 i)
  have hasc : evalAscExpr p st
      (.cast s100 .ascribe ascEVecPtrTy
        (.cast s100 .ptrCast ascEVecPtrTy
          (.local s100 4 (.manyPtr true Ty.u8)))) =
      some (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8), st) :=
    evalAsc_cast p st .ascribe ascEVecPtrTy
      (.cast s100 .ptrCast ascEVecPtrTy
        (.local s100 4 (.manyPtr true Ty.u8)))
      (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8))
      (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8)) st
      hcast1 (evalCast_ascribe_vec32Ptr i)
  have hread : PtrOps.readElem? (ascVecPtr i) (.vector 32 Ty.u8) st.heap =
      .ok (.vector Ty.u8 (ascLanes pbytes i)) := by
    rw [hheap]
    simp [PtrOps.readElem?, ascReadVec pbytes n i hi32]
  have hr : (match (Val.singlePtr (ascVecPtr i) (.vector 32 Ty.u8) : Val) with
      | .singlePtr d elem =>
          match PtrOps.readElem? d elem st.heap with
          | .ok x => some x
          | .error _ => none
      | .manyPtr d elem =>
          match PtrOps.readElem? d elem st.heap with
          | .ok x => some x
          | .error _ => none
      | _ => none) = some (.vector Ty.u8 (ascLanes pbytes i)) := by
    simp [hread]
  have hd := evalAsc_deref p st (.vector 32 Ty.u8)
    (.cast s100 .ascribe ascEVecPtrTy
      (.cast s100 .ptrCast ascEVecPtrTy
        (.local s100 4 (.manyPtr true Ty.u8))))
    (.singlePtr (ascVecPtr i) (.vector 32 Ty.u8))
    (.vector Ty.u8 (ascLanes pbytes i)) st hasc hr
  simpa [ascEVecExpr] using hd

private theorem evalAsc_orRhs (p : Program) (pbytes : Nat → UInt8)
    (b : Nat) (st : State)
    (h3 : Env.lookup st.env 3 = some ⟨3, ascVal pbytes b, .var⟩)
    (h5 : Env.lookup st.env 5 =
      some ⟨5, .vector Ty.u8 (ascLanes pbytes (32 * b)), .const⟩) :
    evalAscExpr p st ascEOrRhs =
      some (ascVal pbytes (b + 1), st) := by
  have hloc3 : evalAscExpr p st ascEAccExpr =
      some (ascVal pbytes b, st) := by
    simpa [ascEAccExpr] using evalAsc_local p st 3 (.vector 32 Ty.u8)
      ⟨3, ascVal pbytes b, .var⟩ h3
  have hloc5 : evalAscExpr p st (.local s100 5 (.vector 32 Ty.u8)) =
      some (.vector Ty.u8 (ascLanes pbytes (32 * b)), st) := by
    simpa using evalAsc_local p st 5 (.vector 32 Ty.u8)
      ⟨5, .vector Ty.u8 (ascLanes pbytes (32 * b)), .const⟩ h5
  have hmap := vectorLaneMap2_bitOr_u8 32
    (laneOr pbytes b) (fun j => (pbytes (32 * b + j)).toNat)
  have hbin : evalBin .bitOr (ascVal pbytes b)
      (.vector Ty.u8 (ascLanes pbytes (32 * b))) =
      .ok (ascVal pbytes (b + 1)) := by
    have h := evalBin_vector_bitwise .bitOr (Or.inr (Or.inl rfl)) Ty.u8
      ((List.range 32).map fun j =>
        Val.scalar (.int false 8 (laneOr pbytes b j)))
      ((List.range 32).map fun j =>
        Val.scalar (.int false 8 (pbytes (32 * b + j)).toNat))
      ((List.range 32).map fun j =>
        Val.scalar (.int false 8
          (laneOr pbytes b j ||| (pbytes (32 * b + j)).toNat)))
      (by simp) (by simpa [ascLanes] using hmap)
    simpa [ascVal, ascLanes, laneOr] using h
  have h := evalAsc_binop p st (.vector 32 Ty.u8) .bitOr
    ascEAccExpr (.local s100 5 (.vector 32 Ty.u8))
    (ascVal pbytes b) (.vector Ty.u8 (ascLanes pbytes (32 * b)))
    (ascVal pbytes (b + 1)) st st hloc3 hloc5 hbin
  simpa [ascEOrRhs] using h

private theorem evalAsc_cond1 (p : Program) (st : State) (n i : Nat)
    (h1 : Env.lookup st.env 1 = some ⟨1, isAsciiNVal n, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    evalAscExpr p st ascECond1 =
      some (.scalar (.bool (decide (i + 32 ≤ n))), st) := by
  have hi : evalAscExpr p st ascEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [ascEIExpr] using
      evalAsc_local p st 2 Ty.u64
        ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hl : Val.ofIntAt? Ty.u64 32 = some (.scalar (.int false 64 32)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have h32 : evalAscExpr p st (.intLit s100 Ty.u64 32) =
      some (.scalar (.int false 64 32), st) :=
    evalAsc_intLit p st Ty.u64 32 _ hl
  have hadd := evalAsc_binop p st Ty.u64 .add
    ascEIExpr (.intLit s100 Ty.u64 32)
    (.scalar (.int false 64 i)) (.scalar (.int false 64 32))
    (.scalar (.int false 64 (i + 32))) st st hi h32
    (evalBin_add_u64 i 32 hsafe)
  have hn : evalAscExpr p st ascENExpr =
      some (.scalar (.int false 64 n), st) := by
    simpa [ascENExpr] using
      evalAsc_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hle := evalAsc_binop p st .bool .le
    (.binop s100 Ty.u64 .add ascEIExpr (.intLit s100 Ty.u64 32)) ascENExpr
    (.scalar (.int false 64 (i + 32))) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i + 32 ≤ n)))) st st hadd hn
    (evalBin_le_u64 (i + 32) n)
  simpa [ascECond1, ascEAdd32] using hle

private theorem evalAsc_cond2 (p : Program) (st : State) (n i : Nat)
    (h1 : Env.lookup st.env 1 = some ⟨1, isAsciiNVal n, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩) :
    evalAscExpr p st ascECond2 =
      some (.scalar (.bool (decide (i < n))), st) := by
  have hi : evalAscExpr p st ascEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [ascEIExpr] using
      evalAsc_local p st 2 Ty.u64
        ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hn : evalAscExpr p st ascENExpr =
      some (.scalar (.int false 64 n), st) := by
    simpa [ascENExpr] using
      evalAsc_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalAsc_binop p st .bool .lt ascEIExpr ascENExpr
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn
    (evalBin_lt_u64 i n)
  simpa [ascECond2] using hlt

private theorem evalAsc_idxDoc (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = ascHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, isAsciiPVal, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    evalAscExpr p st ascEIdxDoc =
      some (.scalar (.int false 8 (pbytes i).toNat), st) := by
  have hp : evalAscExpr p st ascEPExpr = some (isAsciiPVal, st) := by
    simpa [ascEPExpr] using
      evalAsc_local p st 0 (.manyPtr true Ty.u8)
        ⟨0, isAsciiPVal, .const⟩ h0
  have hloc : evalAscExpr p st ascEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [ascEIExpr] using
      evalAsc_local p st 2 Ty.u64
        ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hidxCast : evalAscExpr p st
      (.cast s100 .intCast Ty.usize ascEIExpr) =
      some (.scalar (.int false 64 i), st) :=
    evalAsc_cast p st .intCast Ty.usize ascEIExpr
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hloc (evalCast_intCast_u64_usize i hi64)
  have hev : evalIndex st.heap isAsciiPVal (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
    rw [hheap]
    have hrv := ascReadVal_u8_index pbytes n i hin
    simp [evalIndex, Val.asNat?, isAsciiPVal, hrv, liftAccessExcept]
  have hindex := evalAsc_index p st Ty.u8 ascEPExpr
    (.cast s100 .intCast Ty.usize ascEIExpr)
    isAsciiPVal (.scalar (.int false 64 i))
    (.scalar (.int false 8 (pbytes i).toNat)) st st hp hidxCast hev
  simpa [ascEIdxDoc] using hindex

private theorem evalAsc_condInner (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = ascHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, isAsciiPVal, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    evalAscExpr p st ascECondInner =
      some (.scalar (.bool (!(isAsciiByte (pbytes i)))), st) := by
  have hidx := evalAsc_idxDoc p pbytes n i st hheap h0 h2 hi64 hin
  have hl80 : Val.ofIntAt? Ty.u8 0x80 =
      some (.scalar (.int false 8 0x80)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
  have hc80 : evalAscExpr p st (.intLit s100 Ty.u8 0x80) =
      some (.scalar (.int false 8 0x80), st) :=
    evalAsc_intLit p st Ty.u8 0x80 _ hl80
  have hband := evalAsc_binop p st Ty.u8 .bitAnd
    ascEIdxDoc (.intLit s100 Ty.u8 0x80)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x80))
    (.scalar (.int false 8 ((pbytes i).toNat &&& 0x80))) st st hidx hc80
    (evalBin_bitAnd_u8 (pbytes i).toNat 0x80)
  have hl0 : Val.ofIntAt? Ty.u8 0 = some (.scalar (.int false 8 0)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
  have hc0 : evalAscExpr p st (.intLit s100 Ty.u8 0) =
      some (.scalar (.int false 8 0), st) :=
    evalAsc_intLit p st Ty.u8 0 _ hl0
  have hne := evalAsc_binop p st .bool .ne
    (.binop s100 Ty.u8 .bitAnd ascEIdxDoc (.intLit s100 Ty.u8 0x80))
    (.intLit s100 Ty.u8 0)
    (.scalar (.int false 8 ((pbytes i).toNat &&& 0x80)))
    (.scalar (.int false 8 0))
    (.scalar (.bool (decide (((pbytes i).toNat &&& 0x80) ≠ 0)))) st st
    hband hc0
    (evalBin_ne_u8 ((pbytes i).toNat &&& 0x80) 0)
  have hb := byteHighBool_eq_not_ascii (pbytes i)
  simpa [ascECondInner, hb] using hne

private theorem evalAsc_condReduce (p : Program) (pbytes : Nat → UInt8)
    (b : Nat) (st : State)
    (h3 : Env.lookup st.env 3 = some ⟨3, ascVal pbytes b, .var⟩) :
    evalAscExpr p st ascECondReduce =
      some (.scalar (.bool (!(isAsciiRange pbytes 0 (32 * b)))), st) := by
  rcases vectorOrNat_ascVal_high pbytes b with ⟨m, hm, hiff0⟩
  have hloc : evalAscExpr p st ascEAccExpr =
      some (ascVal pbytes b, st) := by
    simpa [ascEAccExpr] using evalAsc_local p st 3 (.vector 32 Ty.u8)
      ⟨3, ascVal pbytes b, .var⟩ h3
  have hred : evalAscExpr p st ascEReduceExpr =
      some (.scalar (.int false 8 m), st) := by
    have hty : (Ty.u8 == Ty.u8) = true := ty_beq_self Ty.u8
    unfold ascEReduceExpr
    simp only [evalAscExpr]
    rw [hloc]
    simp only [ascVal, hty, if_true, hm]
  have hl80 : Val.ofIntAt? Ty.u8 0x80 =
      some (.scalar (.int false 8 0x80)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
  have hc80 : evalAscExpr p st (.intLit s100 Ty.u8 0x80) =
      some (.scalar (.int false 8 0x80), st) :=
    evalAsc_intLit p st Ty.u8 0x80 _ hl80
  have hband := evalAsc_binop p st Ty.u8 .bitAnd
    ascEReduceExpr (.intLit s100 Ty.u8 0x80)
    (.scalar (.int false 8 m)) (.scalar (.int false 8 0x80))
    (.scalar (.int false 8 (m &&& 0x80))) st st hred hc80
    (evalBin_bitAnd_u8 m 0x80)
  have hl0 : Val.ofIntAt? Ty.u8 0 = some (.scalar (.int false 8 0)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u8]
  have hc0 : evalAscExpr p st (.intLit s100 Ty.u8 0) =
      some (.scalar (.int false 8 0), st) :=
    evalAsc_intLit p st Ty.u8 0 _ hl0
  have hne := evalAsc_binop p st .bool .ne
    (.binop s100 Ty.u8 .bitAnd ascEReduceExpr (.intLit s100 Ty.u8 0x80))
    (.intLit s100 Ty.u8 0)
    (.scalar (.int false 8 (m &&& 0x80))) (.scalar (.int false 8 0))
    (.scalar (.bool (decide ((m &&& 0x80) ≠ 0)))) st st
    hband hc0 (evalBin_ne_u8 (m &&& 0x80) 0)
  have hb := highBool_eq_not_range m pbytes b
    (vectorOrNat_lt 8 _ m hm) hiff0
  simpa [ascECondReduce, hb] using hne

private theorem evalAsc_add32 (p : Program) (st : State) (i : Nat)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    evalAscExpr p st ascEAdd32 =
      some (.scalar (.int false 64 (i + 32)), st) := by
  have hi : evalAscExpr p st ascEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [ascEIExpr] using
      evalAsc_local p st 2 Ty.u64
        ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hl : Val.ofIntAt? Ty.u64 32 = some (.scalar (.int false 64 32)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have h32 : evalAscExpr p st (.intLit s100 Ty.u64 32) =
      some (.scalar (.int false 64 32), st) :=
    evalAsc_intLit p st Ty.u64 32 _ hl
  simpa [ascEAdd32] using
    evalAsc_binop p st Ty.u64 .add ascEIExpr (.intLit s100 Ty.u64 32)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 32))
      (.scalar (.int false 64 (i + 32))) st st hi h32
      (evalBin_add_u64 i 32 hsafe)

private theorem evalAsc_add1 (p : Program) (st : State) (i : Nat)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 1 < 2 ^ 64) :
    evalAscExpr p st ascEAdd1 =
      some (.scalar (.int false 64 (i + 1)), st) := by
  have hi : evalAscExpr p st ascEIExpr =
      some (.scalar (.int false 64 i), st) := by
    simpa [ascEIExpr] using
      evalAsc_local p st 2 Ty.u64
        ⟨2, .scalar (.int false 64 i), .var⟩ h2
  have hl : Val.ofIntAt? Ty.u64 1 = some (.scalar (.int false 64 1)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have h1 : evalAscExpr p st (.intLit s100 Ty.u64 1) =
      some (.scalar (.int false 64 1), st) :=
    evalAsc_intLit p st Ty.u64 1 _ hl
  simpa [ascEAdd1] using
    evalAsc_binop p st Ty.u64 .add ascEIExpr (.intLit s100 Ty.u64 1)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (i + 1))) st st hi h1
      (evalBin_add_u64 i 1 hsafe)

/-! ## Expression run wrappers -/

private theorem depth_pInit : ascExprDepth ascEPInit ≤ 100 := by
  simp [ascExprDepth, ascEPInit, ascEPExpr, ascEIdxUsize, ascEIExpr]
private theorem depth_vecExpr : ascExprDepth ascEVecExpr ≤ 100 := by
  simp [ascExprDepth, ascEVecExpr, ascEVecPtrTy]
private theorem depth_orRhs : ascExprDepth ascEOrRhs ≤ 100 := by
  simp [ascExprDepth, ascEOrRhs, ascEAccExpr]
private theorem depth_cond1 : ascExprDepth ascECond1 ≤ 100 := by
  simp [ascExprDepth, ascECond1, ascEAdd32, ascEIExpr, ascENExpr]
private theorem depth_cond2 : ascExprDepth ascECond2 ≤ 100 := by
  simp [ascExprDepth, ascECond2, ascEIExpr, ascENExpr]
private theorem depth_condInner : ascExprDepth ascECondInner ≤ 100 := by
  simp [ascExprDepth, ascECondInner, ascEIdxDoc, ascEPExpr, ascEIExpr]
private theorem depth_condReduce : ascExprDepth ascECondReduce ≤ 100 := by
  simp [ascExprDepth, ascECondReduce, ascEReduceExpr, ascEAccExpr]
private theorem depth_add32 : ascExprDepth ascEAdd32 ≤ 100 := by
  simp [ascExprDepth, ascEAdd32, ascEIExpr]
private theorem depth_add1 : ascExprDepth ascEAdd1 ≤ 100 := by
  simp [ascExprDepth, ascEAdd1, ascEIExpr]
private theorem depth_splatZero :
    ascExprDepth (.builtin s100 (.vector 32 Ty.u8) .splat
      [.intLit s100 Ty.u8 0]) ≤ 100 := by
  simp [ascExprDepth]

private theorem runAsc_pInit (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i : Nat) (hfuel : 100 ≤ fuel)
    (h0 : Env.lookup st.env 0 = some ⟨0, isAsciiPVal, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) :
    runTask p o fuel (.expr st ascEPInit) =
      .ev (.ok (.manyPtr (ascPtrAt i) Ty.u8) st) :=
  runTask_expr_eval' p o fuel st ascEPInit _
    (Nat.le_trans depth_pInit hfuel)
    (evalAsc_pInit p st i h0 h2 hi64)

private theorem runAsc_vecExpr (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (hheap : st.heap = ascHeap pbytes n)
    (h4 : Env.lookup st.env 4 =
      some ⟨4, .manyPtr (ascPtrAt i) Ty.u8, .const⟩)
    (hi32 : i + 32 ≤ n) :
    runTask p o fuel (.expr st ascEVecExpr) =
      .ev (.ok (.vector Ty.u8 (ascLanes pbytes i)) st) :=
  runTask_expr_eval' p o fuel st ascEVecExpr _
    (Nat.le_trans depth_vecExpr hfuel)
    (evalAsc_vecExpr p pbytes n i st hheap h4 hi32)

private theorem runAsc_orRhs (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (b : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (h3 : Env.lookup st.env 3 = some ⟨3, ascVal pbytes b, .var⟩)
    (h5 : Env.lookup st.env 5 =
      some ⟨5, .vector Ty.u8 (ascLanes pbytes (32 * b)), .const⟩) :
    runTask p o fuel (.expr st ascEOrRhs) =
      .ev (.ok (ascVal pbytes (b + 1)) st) :=
  runTask_expr_eval' p o fuel st ascEOrRhs _
    (Nat.le_trans depth_orRhs hfuel)
    (evalAsc_orRhs p pbytes b st h3 h5)

private theorem runAsc_cond1 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n i : Nat) (hfuel : 100 ≤ fuel)
    (h1 : Env.lookup st.env 1 = some ⟨1, isAsciiNVal n, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    runTask p o fuel (.expr st ascECond1) =
      .ev (.ok (.scalar (.bool (decide (i + 32 ≤ n)))) st) :=
  runTask_expr_eval' p o fuel st ascECond1 _
    (Nat.le_trans depth_cond1 hfuel)
    (evalAsc_cond1 p st n i h1 h2 hsafe)

private theorem runAsc_cond2 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (n i : Nat) (hfuel : 100 ≤ fuel)
    (h1 : Env.lookup st.env 1 = some ⟨1, isAsciiNVal n, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ascECond2) =
      .ev (.ok (.scalar (.bool (decide (i < n)))) st) :=
  runTask_expr_eval' p o fuel st ascECond2 _
    (Nat.le_trans depth_cond2 hfuel)
    (evalAsc_cond2 p st n i h1 h2)

private theorem runAsc_condInner (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (hheap : st.heap = ascHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, isAsciiPVal, .const⟩)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hi64 : i < 2 ^ 64) (hin : i < n) :
    runTask p o fuel (.expr st ascECondInner) =
      .ev (.ok (.scalar (.bool (!(isAsciiByte (pbytes i))))) st) :=
  runTask_expr_eval' p o fuel st ascECondInner _
    (Nat.le_trans depth_condInner hfuel)
    (evalAsc_condInner p pbytes n i st hheap h0 h2 hi64 hin)

private theorem runAsc_condReduce (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (b : Nat) (st : State)
    (hfuel : 100 ≤ fuel)
    (h3 : Env.lookup st.env 3 = some ⟨3, ascVal pbytes b, .var⟩) :
    runTask p o fuel (.expr st ascECondReduce) =
      .ev (.ok (.scalar (.bool (!(isAsciiRange pbytes 0 (32 * b))))) st) :=
  runTask_expr_eval' p o fuel st ascECondReduce _
    (Nat.le_trans depth_condReduce hfuel)
    (evalAsc_condReduce p pbytes b st h3)

private theorem runAsc_add32 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i : Nat) (hfuel : 100 ≤ fuel)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 32 < 2 ^ 64) :
    runTask p o fuel (.expr st ascEAdd32) =
      .ev (.ok (.scalar (.int false 64 (i + 32))) st) :=
  runTask_expr_eval' p o fuel st ascEAdd32 _
    (Nat.le_trans depth_add32 hfuel)
    (evalAsc_add32 p st i h2 hsafe)

private theorem runAsc_add1 (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (i : Nat) (hfuel : 100 ≤ fuel)
    (h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩)
    (hsafe : i + 1 < 2 ^ 64) :
    runTask p o fuel (.expr st ascEAdd1) =
      .ev (.ok (.scalar (.int false 64 (i + 1))) st) :=
  runTask_expr_eval' p o fuel st ascEAdd1 _
    (Nat.le_trans depth_add1 hfuel)
    (evalAsc_add1 p st i h2 hsafe)

private theorem runAsc_initAcc (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 100 ≤ fuel) :
    runTask p o fuel
        (.expr st (.builtin s100 (.vector 32 Ty.u8) .splat
          [.intLit s100 Ty.u8 0])) =
      .ev (.ok initAccVal st) :=
  runTask_expr_eval' p o fuel st _ initAccVal
    (Nat.le_trans depth_splatZero hfuel)
    (by
      simpa [initAccVal] using evalAsc_splat p st 0 (by decide))

/-! ## Statement unfolding helpers -/

private theorem runTask_stmt_skip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) :
    runTask p o (fuel + 1) (.stmt st (.skip s)) = .ex (.normal st) := by
  rw [runTask.eq_def]

private theorem runTask_stmt_seq (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (st1 : State) (r : TaskRes)
    (ha : runTask p o fuel (.stmt st a) = .ex (.normal st1))
    (hb : runTask p o fuel (.stmt st1 b) = r) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) = r := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha, hb]

private theorem runTask_stmt_seq_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (a b : Stmt)
    (v : Val) (st1 : State)
    (ha : runTask p o fuel (.stmt st a) = .ex (.returned v st1)) :
    runTask p o (fuel + 1) (.stmt st (.seq s a b)) =
      .ex (.returned v st1) := by
  rw [runTask.eq_def]
  simp [execThen, TaskRes.asExit, ha]

private theorem runTask_stmt_decl (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (m : Mutability)
    (x : LocalId) (ty : Ty) (init : Expr) (body : Stmt)
    (v : Val) (st1 : State) (r : TaskRes)
    (hinit : runTask p o fuel (.expr st init) = .ev (.ok v st1))
    (hbody : runTask p o fuel
      (.stmt { st1 with env := ⟨x, v, m⟩ :: st1.env } body) = r) :
    runTask p o (fuel + 1) (.stmt st (.decl s m x ty init body)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hinit, hbody]

private theorem runTask_stmt_assign (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (x : LocalId) (rhs : Expr)
    (v : Val) (st1 : State) (env' : Env)
    (hrhs : runTask p o fuel (.expr st rhs) = .ev (.ok v st1))
    (hassign : Env.assign? st1.env x v = .ok env') :
    runTask p o (fuel + 1) (.stmt st (.assign s x rhs)) =
      .ex (.normal { st1 with env := env' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hrhs, hassign]

private theorem runTask_stmt_ite_true (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span)
    (condE : Expr) (tB eB : Stmt) (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbranch : runTask p o fuel (.stmt st tB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_stmt_ite_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (condE : Expr) (tB eB : Stmt)
    (r : TaskRes)
    (hcond : runTask p o fuel (.expr st condE) =
      .ev (.ok (.scalar (.bool false)) st))
    (hbranch : runTask p o fuel (.stmt st eB) = r) :
    runTask p o (fuel + 1) (.stmt st (.ite s condE tB eB)) = r := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond, hbranch]

private theorem runTask_stmt_ret_asc (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (e : Expr) (v : Val) (st' : State)
    (h : runTask p o fuel (.expr st e) = .ev (.ok v st')) :
    runTask p o (fuel + 1) (.stmt st (.ret s e)) = .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, h]

private theorem runTask_stmt_while (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (cond : Expr)
    (cont : Option Expr) (body : Stmt) :
    runTask p o (fuel + 1) (.stmt st (.while s cond cont body)) =
      runTask p o fuel (.loop st cond cont body) := by
  rw [runTask.eq_def]

private theorem runTask_loop_false (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool false)) st)) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      .ex (.normal st) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, Val.asBool?, hcond]

private theorem runTask_loop_returned (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (v : Val) (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o fuel (.stmt st body) =
      .ex (.returned v st')):
    runTask p o (fuel + 1) (.loop st cond none body) =
      .ex (.returned v st') := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

private theorem runTask_loop_normal (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (cond : Expr) (body : Stmt)
    (st' : State)
    (hcond : runTask p o fuel (.expr st cond) =
      .ev (.ok (.scalar (.bool true)) st))
    (hbody : runTask p o fuel (.stmt st body) =
      .ex (.normal st')) :
    runTask p o (fuel + 1) (.loop st cond none body) =
      runTask p o fuel (.loop st' cond none body) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, TaskRes.asExit, Val.asBool?,
    hcond, hbody]

private theorem runAscSkip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 1 ≤ fuel) :
    runTask p o fuel (.stmt st ascESkip) = .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  exact runTask_stmt_skip p o F st s100

private theorem runAscRetTrue (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st ascERetTrue) =
      .ex (.returned (.scalar (.bool true)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hexpr : runTask p o F (.expr st (.boolLit s100 true)) =
      .ev (.ok (.scalar (.bool true)) st) := by
    apply runTask_expr_eval'
    · simp [ascExprDepth]
      omega
    · simp [evalAscExpr]
  have hret := runTask_stmt_ret_asc p o F st s100 (.boolLit s100 true)
    (.scalar (.bool true)) st hexpr
  simpa [ascERetTrue] using hret

private theorem runAscRetFalse (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st ascERetFalse) =
      .ex (.returned (.scalar (.bool false)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hexpr : runTask p o F (.expr st (.boolLit s100 false)) =
      .ev (.ok (.scalar (.bool false)) st) := by
    apply runTask_expr_eval'
    · simp [ascExprDepth]
      omega
    · simp [evalAscExpr]
  have hret := runTask_stmt_ret_asc p o F st s100 (.boolLit s100 false)
    (.scalar (.bool false)) st hexpr
  simpa [ascERetFalse] using hret

/-! ## First loop body execution -/

private def pValAt (b : Nat) : Val :=
  .manyPtr (ascPtrAt (32 * b)) Ty.u8

private def blkVal (pbytes : Nat → UInt8) (b : Nat) : Val :=
  .vector Ty.u8 (ascLanes pbytes (32 * b))

private def extra4Of (b : Nat) (extra : Env) : Env :=
  ⟨4, pValAt b, .const⟩ :: extra

private def extra5Of (pbytes : Nat → UInt8) (b : Nat) (extra : Env) : Env :=
  ⟨5, blkVal pbytes b, .const⟩ :: extra4Of b extra

private theorem ascExtraOk_extra4 (b : Nat) (extra : Env)
    (h : ascExtraOk extra) : ascExtraOk (extra4Of b extra) := by
  unfold extra4Of
  exact ascExtraOk_cons h (by decide) (by decide) (by decide) (by decide)

private theorem ascExtraOk_extra5 (pbytes : Nat → UInt8) (b : Nat)
    (extra : Env) (h : ascExtraOk extra) :
    ascExtraOk (extra5Of pbytes b extra) := by
  unfold extra5Of
  exact ascExtraOk_cons (ascExtraOk_extra4 b extra h)
    (by decide) (by decide) (by decide) (by decide)

private theorem runAscBlockBody (p : Program) (o : ExternOracle)
    (G : Nat) (pbytes : Nat → UInt8) (n b : Nat) (extra : Env)
    (hG : 100 ≤ G) (hextra : ascExtraOk extra)
    (hi32 : 32 * b + 32 ≤ n) (hbound : n + 32 < 2 ^ 64) :
    runTask p o (G + 6)
        (.stmt (ascState pbytes n extra (32 * b) (ascVal pbytes b))
          ascEBlockBody) =
      .ex (.normal
        (ascState pbytes n (extra5Of pbytes b extra) (32 * b)
          (ascVal pbytes (b + 1)))) := by
  let st0 := ascState pbytes n extra (32 * b) (ascVal pbytes b)
  let st4 := ascState pbytes n (extra4Of b extra) (32 * b) (ascVal pbytes b)
  let st5 := ascState pbytes n (extra5Of pbytes b extra) (32 * b)
    (ascVal pbytes b)
  let stAcc := ascState pbytes n (extra5Of pbytes b extra) (32 * b)
    (ascVal pbytes (b + 1))
  have hi64 : 32 * b < 2 ^ 64 := by omega
  have he4 : ascExtraOk (extra4Of b extra) := ascExtraOk_extra4 b extra hextra
  have he5 : ascExtraOk (extra5Of pbytes b extra) :=
    ascExtraOk_extra5 pbytes b extra hextra
  have hpInit : runTask p o (G + 5) (.expr st0 ascEPInit) =
      .ev (.ok (pValAt b) st0) := by
    apply runAsc_pInit p o (G + 5) st0 (32 * b) (by omega)
    · simpa [st0, ascState] using
        ascEnv_lookup0 n extra (32 * b) (ascVal pbytes b) hextra
    · simpa [st0, ascState] using
        ascEnv_lookup2 n extra (32 * b) (ascVal pbytes b) hextra
    · exact hi64
  have hvec : runTask p o (G + 4) (.expr st4 ascEVecExpr) =
      .ev (.ok (blkVal pbytes b) st4) := by
    apply runAsc_vecExpr p o (G + 4) pbytes n (32 * b) st4 (by omega)
    · simp [st4, ascState]
    · simpa [st4, ascState, extra4Of, pValAt] using
        ascEnv_lookup_front4 n extra (32 * b) (ascVal pbytes b) (pValAt b)
    · omega
  have hloc3 : Env.lookup st5.env 3 =
      some ⟨3, ascVal pbytes b, .var⟩ := by
    simpa [st5, ascState] using
      ascEnv_lookup3 n (extra5Of pbytes b extra) (32 * b)
        (ascVal pbytes b) he5
  have hloc5 : Env.lookup st5.env 5 =
      some ⟨5, blkVal pbytes b, .const⟩ := by
    simpa [st5, ascState, extra5Of] using
      ascEnv_lookup_front5 n (extra4Of b extra) (32 * b)
        (ascVal pbytes b) (blkVal pbytes b)
  have horRhs : runTask p o (G + 2) (.expr st5 ascEOrRhs) =
      .ev (.ok (ascVal pbytes (b + 1)) st5) := by
    have h := runAsc_orRhs p o (G + 2) pbytes b st5 (by omega) hloc3
      (by simpa [blkVal] using hloc5)
    simpa using h
  have hassign3 : Env.assign? st5.env 3 (ascVal pbytes (b + 1)) =
      .ok (ascEnv n (extra5Of pbytes b extra) (32 * b)
        (ascVal pbytes (b + 1))) := by
    simpa [st5, ascState] using
      ascEnv_assign3 n (extra5Of pbytes b extra) (32 * b)
        (ascVal pbytes b) (ascVal pbytes (b + 1)) he5
  have hassignRun : runTask p o (G + 3)
      (.stmt st5 (.assign s100 3 ascEOrRhs)) = .ex (.normal stAcc) := by
    have h := runTask_stmt_assign p o (G + 2) st5 s100 3 ascEOrRhs
      (ascVal pbytes (b + 1)) st5
      (ascEnv n (extra5Of pbytes b extra) (32 * b)
        (ascVal pbytes (b + 1))) horRhs hassign3
    simpa [stAcc, st5, ascState] using h
  have hskipAcc : runTask p o (G + 3) (.stmt stAcc ascESkip) =
      .ex (.normal stAcc) :=
    runAscSkip p o (G + 3) stAcc (by omega)
  have hseqAssign : runTask p o (G + 4)
      (.stmt st5 (.seq s100 (.assign s100 3 ascEOrRhs) ascESkip)) =
      .ex (.normal stAcc) :=
    runTask_stmt_seq p o (G + 3) st5 s100
      (.assign s100 3 ascEOrRhs) ascESkip stAcc (.ex (.normal stAcc))
      hassignRun hskipAcc
  have hst5eq : ({ st4 with
      env := ⟨5, blkVal pbytes b, .const⟩ :: st4.env } : State) = st5 := by
    simp [st4, st5, ascState, extra4Of, extra5Of, ascEnv]
  have hdecl5 : runTask p o (G + 5)
      (.stmt st4
        (.decl s100 .const 5 (.vector 32 Ty.u8) ascEVecExpr
          (.seq s100 (.assign s100 3 ascEOrRhs) ascESkip))) =
      .ex (.normal stAcc) := by
    have hbody : runTask p o (G + 4)
        (.stmt { st4 with
          env := ⟨5, blkVal pbytes b, .const⟩ :: st4.env }
          (.seq s100 (.assign s100 3 ascEOrRhs) ascESkip)) =
        .ex (.normal stAcc) := by
      simpa [hst5eq] using hseqAssign
    have h := runTask_stmt_decl p o (G + 4) st4 s100 .const 5
      (.vector 32 Ty.u8) ascEVecExpr
      (.seq s100 (.assign s100 3 ascEOrRhs) ascESkip)
      (blkVal pbytes b) st4 (.ex (.normal stAcc)) hvec hbody
    simpa using h
  have hst4eq : ({ st0 with
      env := ⟨4, pValAt b, .const⟩ :: st0.env } : State) = st4 := by
    simp [st0, st4, ascState, extra4Of, ascEnv]
  have hdecl4 : runTask p o (G + 6)
      (.stmt st0 ascEBlockBody) = .ex (.normal stAcc) := by
    have hbody : runTask p o (G + 5)
        (.stmt { st0 with
          env := ⟨4, pValAt b, .const⟩ :: st0.env }
          (.decl s100 .const 5 (.vector 32 Ty.u8) ascEVecExpr
            (.seq s100 (.assign s100 3 ascEOrRhs) ascESkip))) =
        .ex (.normal stAcc) := by
      simpa [hst4eq] using hdecl5
    have h := runTask_stmt_decl p o (G + 5) st0 s100 .const 4
      (.manyPtr true Ty.u8) ascEPInit
      (.decl s100 .const 5 (.vector 32 Ty.u8) ascEVecExpr
        (.seq s100 (.assign s100 3 ascEOrRhs) ascESkip))
      (pValAt b) st0 (.ex (.normal stAcc)) hpInit hbody
    rw [show G + 6 = (G + 5) + 1 by omega]
    simpa [ascEBlockBody] using h
  simpa [st0, stAcc] using hdecl4

private theorem runAscCont1 (p : Program) (o : ExternOracle)
    (G : Nat) (pbytes : Nat → UInt8) (n b : Nat) (extra : Env)
    (hG : 100 ≤ G) (hextra : ascExtraOk extra)
    (hsafe : 32 * b + 32 < 2 ^ 64) :
    runTask p o (G + 6)
        (.stmt (ascState pbytes n extra (32 * b) (ascVal pbytes (b + 1)))
          ascECont1) =
      .ex (.normal
        (ascState pbytes n extra (32 * (b + 1)) (ascVal pbytes (b + 1)))) := by
  let stAcc := ascState pbytes n extra (32 * b) (ascVal pbytes (b + 1))
  let stNext := ascState pbytes n extra (32 * (b + 1)) (ascVal pbytes (b + 1))
  have h2 : Env.lookup stAcc.env 2 =
      some ⟨2, .scalar (.int false 64 (32 * b)), .var⟩ := by
    simpa [stAcc, ascState] using
      ascEnv_lookup2 n extra (32 * b) (ascVal pbytes (b + 1)) hextra
  have haddRun : runTask p o (G + 4) (.expr stAcc ascEAdd32) =
      .ev (.ok (.scalar (.int false 64 (32 * b + 32))) stAcc) := by
    have h := runAsc_add32 p o (G + 4) stAcc (32 * b) (by omega) h2 hsafe
    simpa using h
  have hassign2 : Env.assign? stAcc.env 2
      (.scalar (.int false 64 (32 * b + 32))) =
      .ok (ascEnv n extra (32 * b + 32) (ascVal pbytes (b + 1))) := by
    simpa [stAcc, ascState] using
      ascEnv_assign2 n extra (32 * b) (32 * b + 32)
        (ascVal pbytes (b + 1)) hextra
  have hassignRun : runTask p o (G + 5)
      (.stmt stAcc (.assign s100 2 ascEAdd32)) = .ex (.normal stNext) := by
    have h := runTask_stmt_assign p o (G + 4) stAcc s100 2 ascEAdd32
      (.scalar (.int false 64 (32 * b + 32))) stAcc
      (ascEnv n extra (32 * b + 32) (ascVal pbytes (b + 1)))
      haddRun hassign2
    have hidx : 32 * (b + 1) = 32 * b + 32 := by omega
    simpa [stNext, stAcc, ascState, hidx] using h
  have hskip : runTask p o (G + 5) (.stmt stNext ascESkip) =
      .ex (.normal stNext) :=
    runAscSkip p o (G + 5) stNext (by omega)
  have hseq : runTask p o (G + 6)
      (.stmt stAcc (.seq s100 (.assign s100 2 ascEAdd32) ascESkip)) =
      .ex (.normal stNext) :=
    runTask_stmt_seq p o (G + 5) stAcc s100
      (.assign s100 2 ascEAdd32) ascESkip stNext (.ex (.normal stNext))
      hassignRun hskip
  simpa [ascECont1, stAcc, stNext] using hseq

private theorem runAscFullBody1 (p : Program) (o : ExternOracle)
    (G : Nat) (pbytes : Nat → UInt8) (n b : Nat) (extra : Env)
    (hG : 100 ≤ G) (hextra : ascExtraOk extra)
    (hi32 : 32 * b + 32 ≤ n) (hbound : n + 32 < 2 ^ 64) :
    runTask p o (G + 7)
        (.stmt (ascState pbytes n extra (32 * b) (ascVal pbytes b))
          ascEFullBody1) =
      .ex (.normal
        (ascState pbytes n (extra5Of pbytes b extra) (32 * (b + 1))
          (ascVal pbytes (b + 1)))) := by
  let st0 := ascState pbytes n extra (32 * b) (ascVal pbytes b)
  let stAcc := ascState pbytes n (extra5Of pbytes b extra) (32 * b)
    (ascVal pbytes (b + 1))
  let stNext := ascState pbytes n (extra5Of pbytes b extra) (32 * (b + 1))
    (ascVal pbytes (b + 1))
  have he5 := ascExtraOk_extra5 pbytes b extra hextra
  have hsafe : 32 * b + 32 < 2 ^ 64 := by omega
  have hblock := runAscBlockBody p o G pbytes n b extra hG hextra hi32 hbound
  have hcont := runAscCont1 p o G pbytes n b (extra5Of pbytes b extra)
    hG he5 hsafe
  have hseq := runTask_stmt_seq p o (G + 6) st0 s100
    ascEBlockBody ascECont1 stAcc (.ex (.normal stNext))
    (by simpa [st0, stAcc] using hblock)
    (by simpa [stAcc, stNext] using hcont)
  rw [show G + 7 = (G + 6) + 1 by omega]
  simpa [ascEFullBody1, st0, stNext] using hseq

private theorem runAscFullBody1_any (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n b : Nat) (extra : Env)
    (hfuel : 107 ≤ fuel) (hextra : ascExtraOk extra)
    (hi32 : 32 * b + 32 ≤ n) (hbound : n + 32 < 2 ^ 64) :
    runTask p o fuel
        (.stmt (ascState pbytes n extra (32 * b) (ascVal pbytes b))
          ascEFullBody1) =
      .ex (.normal
        (ascState pbytes n (extra5Of pbytes b extra) (32 * (b + 1))
          (ascVal pbytes (b + 1)))) := by
  obtain ⟨G, rfl⟩ : ∃ G, fuel = G + 7 := ⟨fuel - 7, by omega⟩
  exact runAscFullBody1 p o G pbytes n b extra (by omega) hextra hi32 hbound

/-! ## Second loop body execution -/

private theorem runAscFullBody2_return (p : Program) (o : ExternOracle)
    (G : Nat) (pbytes : Nat → UInt8) (n i : Nat) (extra : Env)
    (acc : Val)
    (hG : 100 ≤ G) (hextra : ascExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hnon : isAsciiByte (pbytes i) = false) :
    runTask p o (G + 6)
        (.stmt (ascState pbytes n extra i acc) ascEFullBody2) =
      .ex (.returned (.scalar (.bool false))
        (ascState pbytes n extra i acc)) := by
  let st := ascState pbytes n extra i acc
  have hi64 : i < 2 ^ 64 := by omega
  have hcond0 : runTask p o (G + 3) (.expr st ascECondInner) =
      .ev (.ok (.scalar (.bool (!(isAsciiByte (pbytes i))))) st) := by
    apply runAsc_condInner p o (G + 3) pbytes n i st (by omega)
    · simp [st, ascState]
    · simpa [st, ascState] using
        ascEnv_lookup0 n extra i acc hextra
    · simpa [st, ascState] using
        ascEnv_lookup2 n extra i acc hextra
    · exact hi64
    · exact hin
  have hcond : runTask p o (G + 3) (.expr st ascECondInner) =
      .ev (.ok (.scalar (.bool true)) st) := by
    simpa [hnon] using hcond0
  have hbranch : runTask p o (G + 3) (.stmt st ascERetFalse) =
      .ex (.returned (.scalar (.bool false)) st) :=
    runAscRetFalse p o (G + 3) st (by omega)
  have hite : runTask p o (G + 4)
      (.stmt st (.ite s100 ascECondInner ascERetFalse ascESkip)) =
      .ex (.returned (.scalar (.bool false)) st) :=
    runTask_stmt_ite_true p o (G + 3) st s100 ascECondInner ascERetFalse
      ascESkip (.ex (.returned (.scalar (.bool false)) st)) hcond hbranch
  have hinner : runTask p o (G + 5) (.stmt st ascEInnerIf) =
      .ex (.returned (.scalar (.bool false)) st) := by
    have h := runTask_stmt_seq_returned p o (G + 4) st s100
      (.ite s100 ascECondInner ascERetFalse ascESkip) ascESkip
      (.scalar (.bool false)) st hite
    simpa [ascEInnerIf] using h
  have hseq := runTask_stmt_seq_returned p o (G + 5) st s100
    ascEInnerIf ascECont2 (.scalar (.bool false)) st hinner
  rw [show G + 6 = (G + 5) + 1 by omega]
  simpa [ascEFullBody2, st] using hseq

private theorem runAscFullBody2_normal (p : Program) (o : ExternOracle)
    (G : Nat) (pbytes : Nat → UInt8) (n i : Nat) (extra : Env)
    (acc : Val)
    (hG : 100 ≤ G) (hextra : ascExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hasc : isAsciiByte (pbytes i) = true) :
    runTask p o (G + 6)
        (.stmt (ascState pbytes n extra i acc) ascEFullBody2) =
      .ex (.normal (ascState pbytes n extra (i + 1) acc)) := by
  let st := ascState pbytes n extra i acc
  let st1 := ascState pbytes n extra (i + 1) acc
  have hi64 : i < 2 ^ 64 := by omega
  have hsafe1 : i + 1 < 2 ^ 64 := by omega
  have hcond0 : runTask p o (G + 3) (.expr st ascECondInner) =
      .ev (.ok (.scalar (.bool (!(isAsciiByte (pbytes i))))) st) := by
    apply runAsc_condInner p o (G + 3) pbytes n i st (by omega)
    · simp [st, ascState]
    · simpa [st, ascState] using
        ascEnv_lookup0 n extra i acc hextra
    · simpa [st, ascState] using
        ascEnv_lookup2 n extra i acc hextra
    · exact hi64
    · exact hin
  have hcond : runTask p o (G + 3) (.expr st ascECondInner) =
      .ev (.ok (.scalar (.bool false)) st) := by
    simpa [hasc] using hcond0
  have hbranch : runTask p o (G + 3) (.stmt st ascESkip) =
      .ex (.normal st) :=
    runAscSkip p o (G + 3) st (by omega)
  have hite : runTask p o (G + 4)
      (.stmt st (.ite s100 ascECondInner ascERetFalse ascESkip)) =
      .ex (.normal st) :=
    runTask_stmt_ite_false p o (G + 3) st s100 ascECondInner ascERetFalse
      ascESkip (.ex (.normal st)) hcond hbranch
  have hskipInner : runTask p o (G + 4) (.stmt st ascESkip) =
      .ex (.normal st) :=
    runAscSkip p o (G + 4) st (by omega)
  have hinner : runTask p o (G + 5) (.stmt st ascEInnerIf) =
      .ex (.normal st) := by
    have h := runTask_stmt_seq p o (G + 4) st s100
      (.ite s100 ascECondInner ascERetFalse ascESkip) ascESkip st
      (.ex (.normal st)) hite hskipInner
    simpa [ascEInnerIf] using h
  have h2 : Env.lookup st.env 2 =
      some ⟨2, .scalar (.int false 64 i), .var⟩ := by
    simpa [st, ascState] using ascEnv_lookup2 n extra i acc hextra
  have haddRun : runTask p o (G + 3) (.expr st ascEAdd1) =
      .ev (.ok (.scalar (.int false 64 (i + 1))) st) := by
    have h := runAsc_add1 p o (G + 3) st i (by omega) h2 hsafe1
    simpa using h
  have hassign2 : Env.assign? st.env 2 (.scalar (.int false 64 (i + 1))) =
      .ok (ascEnv n extra (i + 1) acc) := by
    simpa [st, ascState] using ascEnv_assign2 n extra i (i + 1) acc hextra
  have hassignRun : runTask p o (G + 4)
      (.stmt st (.assign s100 2 ascEAdd1)) = .ex (.normal st1) := by
    have h := runTask_stmt_assign p o (G + 3) st s100 2 ascEAdd1
      (.scalar (.int false 64 (i + 1))) st (ascEnv n extra (i + 1) acc)
      haddRun hassign2
    simpa [st1, st, ascState] using h
  have hskip1 : runTask p o (G + 4) (.stmt st1 ascESkip) =
      .ex (.normal st1) :=
    runAscSkip p o (G + 4) st1 (by omega)
  have hcont : runTask p o (G + 5) (.stmt st ascECont2) =
      .ex (.normal st1) := by
    have h := runTask_stmt_seq p o (G + 4) st s100
      (.assign s100 2 ascEAdd1) ascESkip st1 (.ex (.normal st1))
      hassignRun hskip1
    simpa [ascECont2] using h
  have hseq := runTask_stmt_seq p o (G + 5) st s100
    ascEInnerIf ascECont2 st (.ex (.normal st1)) hinner hcont
  rw [show G + 6 = (G + 5) + 1 by omega]
  simpa [ascEFullBody2, st, st1] using hseq

private theorem runAscFullBody2_return_any (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (extra : Env)
    (acc : Val)
    (hfuel : 106 ≤ fuel) (hextra : ascExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hnon : isAsciiByte (pbytes i) = false) :
    runTask p o fuel
        (.stmt (ascState pbytes n extra i acc) ascEFullBody2) =
      .ex (.returned (.scalar (.bool false))
        (ascState pbytes n extra i acc)) := by
  obtain ⟨G, rfl⟩ : ∃ G, fuel = G + 6 := ⟨fuel - 6, by omega⟩
  exact runAscFullBody2_return p o G pbytes n i extra acc (by omega)
    hextra hbound hin hnon

private theorem runAscFullBody2_normal_any (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (extra : Env)
    (acc : Val)
    (hfuel : 106 ≤ fuel) (hextra : ascExtraOk extra)
    (hbound : n + 32 < 2 ^ 64) (hin : i < n)
    (hasc : isAsciiByte (pbytes i) = true) :
    runTask p o fuel
        (.stmt (ascState pbytes n extra i acc) ascEFullBody2) =
      .ex (.normal (ascState pbytes n extra (i + 1) acc)) := by
  obtain ⟨G, rfl⟩ : ∃ G, fuel = G + 6 := ⟨fuel - 6, by omega⟩
  exact runAscFullBody2_normal p o G pbytes n i extra acc (by omega)
    hextra hbound hin hasc

/-! ## Range splitting and loops -/

private def ascEnd (n : Nat) : Nat := (n / 32) * 32

private theorem ascEnd_le (n : Nat) : ascEnd n ≤ n := by
  unfold ascEnd
  have hmod := Nat.div_add_mod n 32
  have hrem := Nat.mod_lt n (by decide : 0 < 32)
  omega

private theorem ascEnd_eq (n : Nat) : 32 * (n / 32) = ascEnd n := by
  unfold ascEnd
  rw [Nat.mul_comm]

private theorem isAsciiModel_split (pbytes : Nat → UInt8) (n : Nat) :
    isAsciiModel pbytes n =
      (isAsciiRange pbytes 0 (ascEnd n) &&
        isAsciiRange pbytes (ascEnd n) (n - ascEnd n)) := by
  unfold isAsciiModel
  have hn : n = ascEnd n + (n - ascEnd n) := by
    have hle := ascEnd_le n
    omega
  calc
    isAsciiRange pbytes 0 n
        = isAsciiRange pbytes 0 (ascEnd n + (n - ascEnd n)) :=
          congrArg (isAsciiRange pbytes 0) hn
    _ = (isAsciiRange pbytes 0 (ascEnd n) &&
          isAsciiRange pbytes (0 + ascEnd n) (n - ascEnd n)) :=
          isAsciiRange_add pbytes 0 (ascEnd n) (n - ascEnd n)
    _ = (isAsciiRange pbytes 0 (ascEnd n) &&
          isAsciiRange pbytes (ascEnd n) (n - ascEnd n)) := by simp

private theorem runTailLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 32 < 2 ^ 64) :
    ∀ (k i : Nat) (extra : Env) (acc : Val),
      i + k = n → ascExtraOk extra →
      ∀ (fuel : Nat), 150 + k ≤ fuel →
      ∀ (hit : Bool), hit = !(isAsciiRange pbytes i k) →
        match hit with
        | true =>
            ∃ st', st'.defers = [] ∧
              runTask p o fuel
                (.loop (ascState pbytes n extra i acc)
                  ascECond2 none ascEFullBody2) =
              .ex (.returned (.scalar (.bool false)) st')
        | false =>
            runTask p o fuel
              (.loop (ascState pbytes n extra i acc)
                ascECond2 none ascEFullBody2) =
            .ex (.normal (ascState pbytes n extra n acc)) := by
  intro k
  induction k with
  | zero =>
      intro i extra acc hik hextra fuel hfuel hit hhit
      have hin_eq : i = n := by omega
      subst i
      have hhitF : hit = false := by
        rw [hhit]
        simp [isAsciiRange]
      rw [hhitF]
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hcond0 := runAsc_cond2 p o F
        (ascState pbytes n extra n acc) n n (by omega)
        (by simpa [ascState] using ascEnv_lookup1 n extra n acc hextra)
        (by simpa [ascState] using ascEnv_lookup2 n extra n acc hextra)
      have hcond : runTask p o F
          (.expr (ascState pbytes n extra n acc) ascECond2) =
          .ev (.ok (.scalar (.bool false)) (ascState pbytes n extra n acc)) := by
        simpa [decide_eq_false (by omega : ¬ n < n)] using hcond0
      exact runTask_loop_false p o F (ascState pbytes n extra n acc)
        ascECond2 ascEFullBody2 hcond
  | succ j ih =>
      intro i extra acc hik hextra fuel hfuel hit hhit
      have hin : i < n := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hFj : 150 + j ≤ F := by omega
      have hF106 : 106 ≤ F := by omega
      have hcond0 := runAsc_cond2 p o F (ascState pbytes n extra i acc) n i
        (by omega)
        (by simpa [ascState] using ascEnv_lookup1 n extra i acc hextra)
        (by simpa [ascState] using ascEnv_lookup2 n extra i acc hextra)
      have hcondTrue : runTask p o F
          (.expr (ascState pbytes n extra i acc) ascECond2) =
          .ev (.ok (.scalar (.bool true)) (ascState pbytes n extra i acc)) := by
        simpa [decide_eq_true hin] using hcond0
      have hsplit : isAsciiRange pbytes i (j + 1) =
          (isAsciiByte (pbytes i) && isAsciiRange pbytes (i + 1) j) := by
        rw [show j + 1 = 1 + j by omega, isAsciiRange_add, isAsciiRange_one]
      by_cases hb : isAsciiByte (pbytes i) = true
      · have hrest : isAsciiRange pbytes i (j + 1) =
            isAsciiRange pbytes (i + 1) j := by
          rw [hsplit, hb]; simp
        have hbody := runAscFullBody2_normal_any p o F pbytes n i extra acc
          hF106 hextra hbound hin hb
        have hstep := runTask_loop_normal p o F
          (ascState pbytes n extra i acc) ascECond2 ascEFullBody2
          (ascState pbytes n extra (i + 1) acc) hcondTrue hbody
        have hikNext : (i + 1) + j = n := by omega
        have hhitEq : hit = !(isAsciiRange pbytes (i + 1) j) := by
          rw [hhit, hrest]
        rw [hhitEq]
        by_cases hr : isAsciiRange pbytes (i + 1) j = true
        · have hhitF : (!(isAsciiRange pbytes (i + 1) j) : Bool) = false := by
            simp [hr]
          rw [hhitF]
          have hrec := ih (i + 1) extra acc hikNext hextra F hFj
            false (by simp [hr])
          rw [hstep]
          exact hrec
        · have hrf : isAsciiRange pbytes (i + 1) j = false := by
            cases hcase : isAsciiRange pbytes (i + 1) j <;> simp_all
          have hhitT : (!(isAsciiRange pbytes (i + 1) j) : Bool) = true := by
            simp [hrf]
          rw [hhitT]
          have hrec := ih (i + 1) extra acc hikNext hextra F hFj
            true (by simp [hrf])
          rcases hrec with ⟨st', hdef, hrun⟩
          rw [hstep]
          exact ⟨st', hdef, hrun⟩
      · have hbf : isAsciiByte (pbytes i) = false := by
          cases hcase : isAsciiByte (pbytes i) <;> simp_all
        have hrangeFalse : isAsciiRange pbytes i (j + 1) = false := by
          rw [hsplit, hbf]; simp
        have hhitT : hit = true := by
          rw [hhit, hrangeFalse]; rfl
        rw [hhitT]
        have hbody := runAscFullBody2_return_any p o F pbytes n i extra acc
          hF106 hextra hbound hin hbf
        have hstep := runTask_loop_returned p o F
          (ascState pbytes n extra i acc) ascECond2 ascEFullBody2
          (.scalar (.bool false)) (ascState pbytes n extra i acc) hcondTrue hbody
        refine ⟨ascState pbytes n extra i acc, ?_, hstep⟩
        rfl

private theorem runFirstLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 32 < 2 ^ 64) :
    ∀ (k b : Nat) (extra : Env),
      b + k = n / 32 →
      32 * b ≤ n → ascExtraOk extra →
      ∀ (fuel : Nat), 150 + k ≤ fuel →
        ∃ extra', ascExtraOk extra' ∧
          runTask p o fuel
            (.loop (ascState pbytes n extra (32 * b) (ascVal pbytes b))
              ascECond1 none ascEFullBody1) =
            .ex (.normal
              (ascState pbytes n extra' (32 * (b + k))
                (ascVal pbytes (b + k)))) := by
  intro k
  induction k with
  | zero =>
      intro b extra hbk hle hextra fuel hfuel
      have hbEq : b = n / 32 := by omega
      have hnot : ¬ 32 * b + 32 ≤ n := by
        rw [hbEq]
        have hmod := Nat.div_add_mod n 32
        have hrem := Nat.mod_lt n (by decide : 0 < 32)
        omega
      have hsafe : 32 * b + 32 < 2 ^ 64 := by
        have hle' := hle
        omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hcond0 := runAsc_cond1 p o F
        (ascState pbytes n extra (32 * b) (ascVal pbytes b)) n (32 * b)
        (by omega)
        (by simpa [ascState] using
          ascEnv_lookup1 n extra (32 * b) (ascVal pbytes b) hextra)
        (by simpa [ascState] using
          ascEnv_lookup2 n extra (32 * b) (ascVal pbytes b) hextra)
        hsafe
      have hcond : runTask p o F
          (.expr (ascState pbytes n extra (32 * b) (ascVal pbytes b))
            ascECond1) =
          .ev (.ok (.scalar (.bool false))
            (ascState pbytes n extra (32 * b) (ascVal pbytes b))) := by
        simpa [decide_eq_false hnot] using hcond0
      have hloop := runTask_loop_false p o F
        (ascState pbytes n extra (32 * b) (ascVal pbytes b))
        ascECond1 ascEFullBody1 hcond
      refine ⟨extra, hextra, ?_⟩
      have hidx : 32 * (b + 0) = 32 * b := by omega
      have hacc : b + 0 = b := by omega
      rw [hidx, hacc]
      exact hloop
  | succ j ih =>
      intro b extra hbk hle hextra fuel hfuel
      have hb1lt : b + 1 ≤ n / 32 := by omega
      have hmul : 32 * (b + 1) ≤ 32 * (n / 32) :=
        Nat.mul_le_mul_left 32 hb1lt
      have hleEnd : 32 * (n / 32) ≤ n := by
        rw [ascEnd_eq n]
        exact ascEnd_le n
      have hi32 : 32 * b + 32 ≤ n := by
        have h := hmul
        omega
      have hsafe : 32 * b + 32 < 2 ^ 64 := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hFj : 150 + j ≤ F := by
        have h' : (150 + j) + 1 ≤ F + 1 := by
          calc (150 + j) + 1 = 150 + (j + 1) := by omega
            _ ≤ F + 1 := hfuel
        omega
      have hF107 : 107 ≤ F := by omega
      have he5 := ascExtraOk_extra5 pbytes b extra hextra
      have hcond0 := runAsc_cond1 p o F
        (ascState pbytes n extra (32 * b) (ascVal pbytes b)) n (32 * b)
        (by omega)
        (by simpa [ascState] using
          ascEnv_lookup1 n extra (32 * b) (ascVal pbytes b) hextra)
        (by simpa [ascState] using
          ascEnv_lookup2 n extra (32 * b) (ascVal pbytes b) hextra)
        hsafe
      have hcondTrue : runTask p o F
          (.expr (ascState pbytes n extra (32 * b) (ascVal pbytes b))
            ascECond1) =
          .ev (.ok (.scalar (.bool true))
            (ascState pbytes n extra (32 * b) (ascVal pbytes b))) := by
        simpa [decide_eq_true hi32] using hcond0
      have hbody := runAscFullBody1_any p o F pbytes n b extra
        hF107 hextra hi32 hbound
      have hstep := runTask_loop_normal p o F
        (ascState pbytes n extra (32 * b) (ascVal pbytes b))
        ascECond1 ascEFullBody1
        (ascState pbytes n (extra5Of pbytes b extra) (32 * (b + 1))
          (ascVal pbytes (b + 1))) hcondTrue hbody
      have hbkNext : (b + 1) + j = n / 32 := by omega
      have hleNext : 32 * (b + 1) ≤ n := by omega
      obtain ⟨extra', hExtra', hrec⟩ :=
        ih (b + 1) (extra5Of pbytes b extra)
          hbkNext hleNext he5 F hFj
      refine ⟨extra', hExtra', ?_⟩
      rw [hstep]
      have hrec' := hrec
      rw [show 32 * ((b + 1) + j) = 32 * (b + (j + 1)) by omega,
          show (b + 1) + j = b + (j + 1) by omega] at hrec'
      exact hrec'

/-! ## Main body execution -/

private theorem runAscBody (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 32 < 2 ^ 64) :
    ∃ v st', st'.defers = [] ∧
      runTask p o (298 + n)
        (.stmt (ascEntryState pbytes n) ascBody) =
          .ex (.returned v st') ∧
      v = .scalar (.bool (isAsciiModel pbytes n)) := by
  let stParam := ascEntryState pbytes n
  let st0 := ascState pbytes n [] 0 initAccVal
  let st2 : State :=
    { stParam with
      env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env }
  have hinitI : runTask p o (297 + n)
      (.expr stParam (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stParam) := by
    apply runTask_expr_eval'
    · simp [ascExprDepth]
      omega
    · simp [evalAscExpr, Val.ofIntAt?, SVal.ofIntAt?, Ty.u64]
  have haccInit : runTask p o (296 + n)
      (.expr st2 (.builtin s100 (.vector 32 Ty.u8) .splat
        [.intLit s100 Ty.u8 0])) =
      .ev (.ok initAccVal st2) :=
    runAsc_initAcc p o (296 + n) st2 (by omega)
  have hst3 : ({ st2 with
      env := ⟨3, initAccVal, .var⟩ :: st2.env } : State) = st0 := by
    simp [st2, stParam, st0, ascState, ascEntryState, ascEnv, ascParams,
      ascHeap, isAsciiStartState, initialState]
  have hExtra0 : ascExtraOk ([] : Env) := by
    simp [ascExtraOk, Env.lookup]
  have hk0 : 0 + n / 32 = n / 32 := by omega
  have hle0 : 32 * 0 ≤ n := by omega
  have hfuel1 : 150 + n / 32 ≤ 294 + n := by
    have hdiv := Nat.div_le_self n 32
    omega
  have hstart : ascState pbytes n [] 0 initAccVal =
      ascState pbytes n [] (32 * 0) (ascVal pbytes 0) := by
    rw [show 32 * 0 = 0 from rfl, ← ascVal_zero pbytes]
  rcases runFirstLoop p o pbytes n hbound (n / 32) 0 [] hk0 hle0 hExtra0
      (294 + n) hfuel1 with ⟨extra1, hExtra1, hrun1⟩
  let stEnd := ascState pbytes n extra1 (ascEnd n) (ascVal pbytes (n / 32))
  have hfinal1 :
      ascState pbytes n extra1 (32 * (0 + n / 32))
          (ascVal pbytes (0 + n / 32)) = stEnd := by
    have h1 : 32 * (0 + n / 32) = ascEnd n := by
      rw [show 0 + n / 32 = n / 32 by omega]
      exact ascEnd_eq n
    have h2 : 0 + n / 32 = n / 32 := by omega
    simp only [stEnd]
    rw [h1, h2]
  have hrun1' : runTask p o (294 + n)
      (.loop (ascState pbytes n [] 0 initAccVal)
        ascECond1 none ascEFullBody1) =
      .ex (.normal stEnd) := by
    rw [hstart]
    have h := hrun1
    rw [hfinal1] at h
    exact h
  have hwhile1 : runTask p o (295 + n)
      (.stmt st0 ascEWhile1) = .ex (.normal stEnd) := by
    have h := runTask_stmt_while p o (294 + n) st0 s100 ascECond1
      none ascEFullBody1
    rw [show 295 + n = (294 + n) + 1 by omega]
    exact h.trans hrun1'
  have hAfter : ∃ v st', st'.defers = [] ∧
      runTask p o (296 + n) (.stmt st0 ascEBodyAfterAcc) =
        .ex (.returned v st') ∧
      v = .scalar (.bool (isAsciiModel pbytes n)) := by
    have h3End : Env.lookup stEnd.env 3 =
        some ⟨3, ascVal pbytes (n / 32), .var⟩ := by
      simpa [stEnd, ascState] using
        ascEnv_lookup3 n extra1 (ascEnd n) (ascVal pbytes (n / 32)) hExtra1
    have hcondReduce0 := runAsc_condReduce p o (293 + n) pbytes
      (n / 32) stEnd (by omega) h3End
    have hcondReduce : runTask p o (293 + n)
        (.expr stEnd ascECondReduce) =
        .ev (.ok (.scalar (.bool
          (!(isAsciiRange pbytes 0 (ascEnd n))))) stEnd) := by
      have hs : 32 * (n / 32) = ascEnd n := ascEnd_eq n
      simpa [hs] using hcondReduce0
    by_cases hr : isAsciiRange pbytes 0 (ascEnd n) = true
    · -- complete blocks are ASCII
      have hcondFalse : runTask p o (293 + n)
          (.expr stEnd ascECondReduce) =
          .ev (.ok (.scalar (.bool false)) stEnd) := by
        simpa [hr] using hcondReduce
      have hskip : runTask p o (293 + n) (.stmt stEnd ascESkip) =
          .ex (.normal stEnd) :=
        runAscSkip p o (293 + n) stEnd (by omega)
      have hiteFalse : runTask p o (294 + n)
          (.stmt stEnd
            (.ite s100 ascECondReduce ascERetFalse ascESkip)) =
          .ex (.normal stEnd) := by
        have h := runTask_stmt_ite_false p o (293 + n) stEnd s100
          ascECondReduce ascERetFalse ascESkip (.ex (.normal stEnd))
          hcondFalse hskip
        simpa [show (293 + n) + 1 = 294 + n by omega] using h
      have hik : ascEnd n + (n - ascEnd n) = n := by
        have hle := ascEnd_le n
        omega
      have hfuel2 : 150 + (n - ascEnd n) ≤ 292 + n := by
        have hle := ascEnd_le n
        omega
      have htail := runTailLoop p o pbytes n hbound
        (n - ascEnd n) (ascEnd n) extra1 (ascVal pbytes (n / 32))
        hik hExtra1 (292 + n) hfuel2
        (!(isAsciiRange pbytes (ascEnd n) (n - ascEnd n))) rfl
      by_cases ht : isAsciiRange pbytes (ascEnd n) (n - ascEnd n) = true
      · -- tail is ASCII: return true
        let stN := ascState pbytes n extra1 n (ascVal pbytes (n / 32))
        have htailN : runTask p o (292 + n)
            (.loop stEnd ascECond2 none ascEFullBody2) =
            .ex (.normal stN) := by
          simpa [ht, stEnd, stN] using htail
        have hwhile2 : runTask p o (293 + n)
            (.stmt stEnd ascEWhile2) = .ex (.normal stN) := by
          have h := runTask_stmt_while p o (292 + n) stEnd s100 ascECond2
            none ascEFullBody2
          rw [show 293 + n = (292 + n) + 1 by omega]
          exact h.trans htailN
        have hret : runTask p o (293 + n)
            (.stmt stN ascERetTrue) =
            .ex (.returned (.scalar (.bool true)) stN) :=
          runAscRetTrue p o (293 + n) stN (by omega)
        have hrest2 : runTask p o (294 + n)
            (.stmt stEnd (.seq s100 ascEWhile2 ascERetTrue)) =
            .ex (.returned (.scalar (.bool true)) stN) := by
          have h := runTask_stmt_seq p o (293 + n) stEnd s100
            ascEWhile2 ascERetTrue stN
            (.ex (.returned (.scalar (.bool true)) stN)) hwhile2 hret
          simpa [show (293 + n) + 1 = 294 + n by omega] using h
        have hrestAfter : runTask p o (295 + n)
            (.stmt stEnd ascERestAfterReduce) =
            .ex (.returned (.scalar (.bool true)) stN) := by
          have h := runTask_stmt_seq p o (294 + n) stEnd s100
            (.ite s100 ascECondReduce ascERetFalse ascESkip)
            (.seq s100 ascEWhile2 ascERetTrue)
            stEnd (.ex (.returned (.scalar (.bool true)) stN))
            hiteFalse hrest2
          simpa [ascERestAfterReduce, show (294 + n) + 1 = 295 + n by omega]
            using h
        have hrunAfter : runTask p o (296 + n)
            (.stmt st0 ascEBodyAfterAcc) =
            .ex (.returned (.scalar (.bool true)) stN) := by
          have h := runTask_stmt_seq p o (295 + n) st0 s100
            ascEWhile1 ascERestAfterReduce stEnd
            (.ex (.returned (.scalar (.bool true)) stN)) hwhile1 hrestAfter
          simpa [ascEBodyAfterAcc, show (295 + n) + 1 = 296 + n by omega]
            using h
        have hm : isAsciiModel pbytes n = true := by
          rw [isAsciiModel_split, hr, ht]
          rfl
        refine ⟨.scalar (.bool true), stN, ?_, hrunAfter, ?_⟩
        · simp [stN, ascState, initialState]
        · rw [hm]
      · -- tail is not ASCII: return false
        have htf : isAsciiRange pbytes (ascEnd n) (n - ascEnd n) = false := by
          cases hcase : isAsciiRange pbytes (ascEnd n) (n - ascEnd n) <;>
            simp_all
        have htailT : ∃ st', st'.defers = [] ∧
            runTask p o (292 + n)
              (.loop stEnd ascECond2 none ascEFullBody2) =
              .ex (.returned (.scalar (.bool false)) st') := by
          simpa [htf, stEnd] using htail
        rcases htailT with ⟨st', hdef, hrun⟩
        have hwhile2 : runTask p o (293 + n)
            (.stmt stEnd ascEWhile2) =
            .ex (.returned (.scalar (.bool false)) st') := by
          have h := runTask_stmt_while p o (292 + n) stEnd s100 ascECond2
            none ascEFullBody2
          rw [show 293 + n = (292 + n) + 1 by omega]
          exact h.trans hrun
        have hrest2 : runTask p o (294 + n)
            (.stmt stEnd (.seq s100 ascEWhile2 ascERetTrue)) =
            .ex (.returned (.scalar (.bool false)) st') := by
          have h := runTask_stmt_seq_returned p o (293 + n) stEnd s100
            ascEWhile2 ascERetTrue (.scalar (.bool false)) st' hwhile2
          simpa [show (293 + n) + 1 = 294 + n by omega] using h
        have hrestAfter : runTask p o (295 + n)
            (.stmt stEnd ascERestAfterReduce) =
            .ex (.returned (.scalar (.bool false)) st') := by
          have h := runTask_stmt_seq p o (294 + n) stEnd s100
            (.ite s100 ascECondReduce ascERetFalse ascESkip)
            (.seq s100 ascEWhile2 ascERetTrue)
            stEnd (.ex (.returned (.scalar (.bool false)) st'))
            hiteFalse hrest2
          simpa [ascERestAfterReduce, show (294 + n) + 1 = 295 + n by omega]
            using h
        have hrunAfter : runTask p o (296 + n)
            (.stmt st0 ascEBodyAfterAcc) =
            .ex (.returned (.scalar (.bool false)) st') := by
          have h := runTask_stmt_seq p o (295 + n) st0 s100
            ascEWhile1 ascERestAfterReduce stEnd
            (.ex (.returned (.scalar (.bool false)) st')) hwhile1 hrestAfter
          simpa [ascEBodyAfterAcc, show (295 + n) + 1 = 296 + n by omega]
            using h
        have hm : isAsciiModel pbytes n = false := by
          rw [isAsciiModel_split, hr, htf]
          rfl
        refine ⟨.scalar (.bool false), st', hdef, hrunAfter, ?_⟩
        rw [hm]
    · -- complete blocks are not ASCII: return false
      have hrf : isAsciiRange pbytes 0 (ascEnd n) = false := by
        cases hcase : isAsciiRange pbytes 0 (ascEnd n) <;> simp_all
      have hcondTrue : runTask p o (293 + n)
          (.expr stEnd ascECondReduce) =
          .ev (.ok (.scalar (.bool true)) stEnd) := by
        simpa [hrf] using hcondReduce
      have hret : runTask p o (293 + n)
          (.stmt stEnd ascERetFalse) =
          .ex (.returned (.scalar (.bool false)) stEnd) :=
        runAscRetFalse p o (293 + n) stEnd (by omega)
      have hiteTrue : runTask p o (294 + n)
          (.stmt stEnd
            (.ite s100 ascECondReduce ascERetFalse ascESkip)) =
          .ex (.returned (.scalar (.bool false)) stEnd) := by
        have h := runTask_stmt_ite_true p o (293 + n) stEnd s100
          ascECondReduce ascERetFalse ascESkip
          (.ex (.returned (.scalar (.bool false)) stEnd))
          hcondTrue hret
        simpa [show (293 + n) + 1 = 294 + n by omega] using h
      have hrestAfter : runTask p o (295 + n)
          (.stmt stEnd ascERestAfterReduce) =
          .ex (.returned (.scalar (.bool false)) stEnd) := by
        have h := runTask_stmt_seq_returned p o (294 + n) stEnd s100
          (.ite s100 ascECondReduce ascERetFalse ascESkip)
          (.seq s100 ascEWhile2 ascERetTrue)
          (.scalar (.bool false)) stEnd hiteTrue
        simpa [ascERestAfterReduce, show (294 + n) + 1 = 295 + n by omega]
          using h
      have hrunAfter : runTask p o (296 + n)
          (.stmt st0 ascEBodyAfterAcc) =
          .ex (.returned (.scalar (.bool false)) stEnd) := by
        have h := runTask_stmt_seq p o (295 + n) st0 s100
          ascEWhile1 ascERestAfterReduce stEnd
          (.ex (.returned (.scalar (.bool false)) stEnd)) hwhile1 hrestAfter
        simpa [ascEBodyAfterAcc, show (295 + n) + 1 = 296 + n by omega]
          using h
      have hm : isAsciiModel pbytes n = false := by
        rw [isAsciiModel_split, hrf]
        rfl
      refine ⟨.scalar (.bool false), stEnd, ?_, hrunAfter, ?_⟩
      · simp [stEnd, ascState, initialState]
      · rw [hm]
  rcases hAfter with ⟨v, st', hdef, hrunAfter, hv⟩
  have hdecl3 : runTask p o (297 + n)
      (.stmt st2
        (.decl s100 .var 3 (.vector 32 Ty.u8)
          (.builtin s100 (.vector 32 Ty.u8) .splat
            [.intLit s100 Ty.u8 0])
          ascEBodyAfterAcc)) =
      .ex (.returned v st') := by
    have hbodyState : runTask p o (296 + n)
        (.stmt { st2 with
          env := ⟨3, initAccVal, .var⟩ :: st2.env } ascEBodyAfterAcc) =
        .ex (.returned v st') := by
      rw [hst3]
      exact hrunAfter
    have h := runTask_stmt_decl p o (296 + n) st2 s100 .var 3
      (.vector 32 Ty.u8)
      (.builtin s100 (.vector 32 Ty.u8) .splat [.intLit s100 Ty.u8 0])
      ascEBodyAfterAcc initAccVal st2 (.ex (.returned v st'))
      haccInit hbodyState
    simpa [show (296 + n) + 1 = 297 + n by omega] using h
  have hdecl2 : runTask p o (298 + n)
      (.stmt stParam ascBody) = .ex (.returned v st') := by
    have hst2 : ({ stParam with
        env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env } :
        State) = st2 := by
      simp [st2]
    have hbodyState : runTask p o (297 + n)
        (.stmt { stParam with
          env := ⟨2, .scalar (.int false 64 0), .var⟩ :: stParam.env }
          (.decl s100 .var 3 (.vector 32 Ty.u8)
            (.builtin s100 (.vector 32 Ty.u8) .splat
              [.intLit s100 Ty.u8 0])
            ascEBodyAfterAcc)) =
        .ex (.returned v st') := by
      rw [hst2]
      exact hdecl3
    have h := runTask_stmt_decl p o (297 + n) stParam s100 .var 2 Ty.u64
      (.intLit s100 Ty.u64 0)
      (.decl s100 .var 3 (.vector 32 Ty.u8)
        (.builtin s100 (.vector 32 Ty.u8) .splat
          [.intLit s100 Ty.u8 0])
        ascEBodyAfterAcc)
      (.scalar (.int false 64 0)) stParam (.ex (.returned v st'))
      hinitI hbodyState
    rw [show 298 + n = (297 + n) + 1 by omega]
    simpa [ascBody, ascEBodyAfterAcc] using h
  exact ⟨v, st', hdef, by simpa [stParam] using hdecl2, hv⟩

theorem isAscii_program_wf :
    isAsciiProgram.wf = true := by
  decide

theorem isAscii_program_denotation (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 32 < 2 ^ 64) :
    ∃ v st,
      call isAsciiProgram ExternOracle.never (300 + n) 0
          [isAsciiPVal, isAsciiNVal n]
          (isAsciiStartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (isAsciiModel pbytes n)) := by
  obtain ⟨v, st', hdef, hbody, hv⟩ :=
    runAscBody isAsciiProgram ExternOracle.never pbytes n hbound
  let f := isAsciiFunc
  let stCall := isAsciiStartState pbytes n
  let stBlockStart : State :=
    { stCall with
      env := Env.ofParams f.params [isAsciiPVal, isAsciiNVal n], defers := [] }
  have hfunc : isAsciiProgram.func? 0 = some f := by
    simp [isAsciiProgram, f, isAsciiFunc, Program.func?]
  have hparam : Env.ofParams f.params [isAsciiPVal, isAsciiNVal n] =
      ascParams n := rfl
  have hstBlockStart : stBlockStart = ascEntryState pbytes n := by
    simp [stBlockStart, stCall, ascEntryState, hparam]
  have hbodyStmt : runTask isAsciiProgram ExternOracle.never (298 + n)
      (.stmt stBlockStart f.body) = .ex (.returned v st') := by
    have hf : f.body = ascBody := isAsciiBody_eq
    rw [hstBlockStart, hf]
    exact hbody
  have hbodyBlock : runTask isAsciiProgram ExternOracle.never (299 + n)
      (.stmt stBlockStart (.block f.span f.body)) =
      .ex (.returned v { st' with defers := stBlockStart.defers }) := by
    have h := runTask_stmt_block_returned isAsciiProgram ExternOracle.never
      (297 + n) stBlockStart f.span f.body v st' (by
        rw [show (297 + n) + 1 = 298 + n by omega]
        simpa [stBlockStart] using hbodyStmt) hdef
    rw [show 299 + n = (297 + n) + 2 by omega]
    exact h
  have hlen : ([isAsciiPVal, isAsciiNVal n] : List Val).length =
      f.params.length := by
    simp [f, isAsciiFunc]
  have hty : v.hasTy f.ret = true := by
    rw [hv]
    simp [f, isAsciiFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned isAsciiProgram ExternOracle.never
    (299 + n) 0 [isAsciiPVal, isAsciiNVal n] stCall f v
    { st' with defers := stBlockStart.defers } hfunc hlen
    (by simpa [stBlockStart] using hbodyBlock) hty
  let finalSt : State :=
    { st' with env := stCall.env, defers := stCall.defers }
  have hcall' : runTask isAsciiProgram ExternOracle.never (300 + n)
      (.call 0 [isAsciiPVal, isAsciiNVal n] (isAsciiStartState pbytes n)) =
      .run (.ok v finalSt) := by
    rw [show 300 + n = (299 + n) + 1 by omega]
    simpa [stCall, stBlockStart, finalSt] using hcall
  refine ⟨v, finalSt, ?_, hv⟩
  simp only [call]
  rw [hcall']
  rfl

theorem witness_isAscii_empty :
    isAsciiModel (fun _ => 0xFF) 0 = true := by
  decide

theorem witness_isAscii_ascii :
    isAsciiModel (fun _ => 0x7F) 40 = true := by
  decide

theorem witness_isAscii_high_block :
    isAsciiModel (fun j => if j = 31 then 0x80 else 0x61) 40 = false := by
  decide

theorem witness_isAscii_high_tail :
    isAsciiModel (fun j => if j = 39 then 0x80 else 0x61) 40 = false := by
  decide

theorem witness_isAscii_program_ascii :
    ∃ v st, call isAsciiProgram ExternOracle.never (300 + 40) 0
        [isAsciiPVal, isAsciiNVal 40]
        (isAsciiStartState (fun _ => 0x61) 40) = .ok v st ∧
      v = .scalar (.bool true) := by
  have hbound : 40 + 32 < 2 ^ 64 := by decide
  obtain ⟨v, st, hcall, hv⟩ :=
    isAscii_program_denotation (fun _ => 0x61) 40 hbound
  have hm : isAsciiModel (fun _ => 0x61) 40 = true := by decide
  refine ⟨v, st, hcall, ?_⟩
  rw [hv, hm]

end Zjson.Theory.ZigSubset.SourceClosure
