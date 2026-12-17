/-
# Number-scalar spans: constituents, grammar, and the run end

This module bridges the model's number grammar (`Core.Phases`: `numGrammarRef`,
`numDigitRun`, `numFracStep`, `numExpStep`, `scalarEnd`) to the reference's
number scan (`LeanLLVM.JSON`: `numRun`, `numRunFrom`, `numLexB`, and
`numConstituentN`'s byte counterpart `NumConstituent`) on the logical document
`List Nat`. The logical bytes are
related to the reference carrier only under the `UInt8.ofNat` losslessness bound
`∀ j, j < length → getD j 0 < 256`; without it the two views disagree (`0x131`
truncates to `0x31`).

What is proved: the number-constituent test on logical bytes is the reference
`NumConstituent` under the byte bound; the model grammar's acceptance flag equals
the reference span validator's answer on the whole run, and acceptance forces the
declared length inside the byte list; an accepted span consists only of
constituents; the reference run at a position is the logical slice up to its stop,
so the reference run end equals the span end when the run stops there; and the
model's `scalarEnd` equals `numRunStop` under grammar acceptance of the span the
model validates plus the stop fact at the span's end.

Two boundaries are stated rather than crossed. First, only the Bool face of
`numGrammarRef` is bridged: its second component is the reject index, which has
no `numLexB` counterpart, so no index agreement is claimed. Second, the equality
`scalarEnd = numRunStop` is conditional on the stop fact; it is not an
unconditional identity, and the `1x` document refutes the unconditional form:
there the model's scalar end is `2` while the reference run stops at `1`
(`Divergences.divergence_scalar_number_overrun` is the same row at the public
outcome level). The stop fact is derivable when `scalarEnd < ip`
(`numConstituentN_scalarEnd_false_of_lt`) and is a genuine hypothesis only when
`scalarEnd = ip < n`.

The definitions read are `Core/Phases.lean`'s number grammar and `scalarEnd`, and
`vendor/leanllvm-json/LeanLLVM/JSON/{Bytes,Scan}.lean`'s run and span validator;
the byte-view lemmas are `Reference/Bytes.lean` and
`StringBody/Domains.lean`.
-/
import Zjson.ParserProof.ReferenceFull.Defs
import Zjson.ParserProof.Reference.Bytes
import Zjson.ParserProof.StringBody.Domains

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.ReferenceFull

open LeanLLVM.JSON
open Zjson.ParserProof.Core
open Zjson.ParserProof.Agreement

/-! ## Number constituents on the logical byte list -/

/-- The number-constituent test on a logical byte code: the `Nat` face of
`NumConstituent`. -/
def numConstituentN (c : Nat) : Bool :=
  numDigit c || decide (c = 0x2E) || decide (c = 0x65) || decide (c = 0x45) ||
    decide (c = 0x2B) || decide (c = 0x2D)

/-- The `Nat` digit test is the reference's `IsDigitB` on the lossless byte. -/
theorem numDigit_eq_isDigitB {c : Nat} (hc : c < 256) :
    numDigit c = IsDigitB (UInt8.ofNat c) := by
  have hc' : c < UInt8.size := by simpa [UInt8.size] using hc
  have h48 : UInt8.toNat (48 : UInt8) = 48 := by decide
  have h57 : UInt8.toNat (57 : UInt8) = 57 := by decide
  simp only [numDigit, IsDigitB, UInt8.le_ofNat_iff hc', UInt8.ofNat_le_iff hc',
    Bool.decide_and, h48, h57]

/-- `UInt8.ofNat` decides equality of two naturals below `256`. -/
theorem uint8_decide_ofNat_eq {c k : Nat} (hc : c < 256) (hk : k < 256) :
    decide (UInt8.ofNat c = UInt8.ofNat k) = decide (c = k) := by
  by_cases h : c = k
  · subst h; simp
  · have hne : UInt8.ofNat c ≠ UInt8.ofNat k :=
      fun e => h ((Reference.ofNat_eq_iff hc hk).mp e)
    simp [h, hne]

/-- The constituent test on logical bytes is the reference `NumConstituent` on
the lossless byte. -/
theorem numConstituentN_eq {c : Nat} (hc : c < 256) :
    numConstituentN c = NumConstituent (UInt8.ofNat c) := by
  have h2e : decide (UInt8.ofNat c = (0x2E : UInt8)) = decide (c = 0x2E) := by
    simpa using uint8_decide_ofNat_eq (c := c) (k := 0x2E) hc (by decide)
  have h65 : decide (UInt8.ofNat c = (0x65 : UInt8)) = decide (c = 0x65) := by
    simpa using uint8_decide_ofNat_eq (c := c) (k := 0x65) hc (by decide)
  have h45 : decide (UInt8.ofNat c = (0x45 : UInt8)) = decide (c = 0x45) := by
    simpa using uint8_decide_ofNat_eq (c := c) (k := 0x45) hc (by decide)
  have h2b : decide (UInt8.ofNat c = (0x2B : UInt8)) = decide (c = 0x2B) := by
    simpa using uint8_decide_ofNat_eq (c := c) (k := 0x2B) hc (by decide)
  have h2d : decide (UInt8.ofNat c = (0x2D : UInt8)) = decide (c = 0x2D) := by
    simpa using uint8_decide_ofNat_eq (c := c) (k := 0x2D) hc (by decide)
  simp only [numConstituentN, NumConstituent, numDigit_eq_isDigitB hc,
    h2e, h65, h45, h2b, h2d]

/-- A whitespace byte is not a number constituent: the run stops there. -/
theorem numConstituentN_space {c : Nat} (h : isWsSpace c = true) :
    numConstituentN c = false := by
  have hc : ((c = 32 ∨ c = 10) ∨ c = 13) ∨ c = 9 := by
    simpa [isWsSpace, Bool.or_eq_true, beq_iff_eq] using h
  rcases hc with ((rfl | rfl) | rfl) | rfl <;> decide +kernel

/-- A below-length lookup in the byte view is the source list's byte. -/
theorem bytesOf_getElem?_getD {q : List Nat} {j : Nat} (hj : j < q.length) :
    (bytesOf q)[j]? = some (UInt8.ofNat (q.getD j 0)) := by
  rw [Reference.bytesOf_getElem?_map]
  have hget : q[j]? = some (q.getD j 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp
  rw [hget]
  rfl



/-- The digit run is bounded by the span it scans. -/
theorem numDigitRun_le (p : List Nat) (n i : Nat) : numDigitRun p n i ≤ n - i := by
  unfold numDigitRun
  have h := (List.takeWhile_prefix (l := List.range (n - i))
    (p := fun j => numDigit (p.getD (i + j) 0))).length_le
  simpa using h

/-- Every position inside the digit run holds a digit. -/
theorem numDigitRun_spec {p : List Nat} {n i j : Nat} (hj : j < numDigitRun p n i) :
    numDigit (p.getD (i + j) 0) = true := by
  simp only [numDigitRun] at hj
  have hall : ∀ x ∈ (List.range (n - i)).takeWhile (fun t => numDigit (p.getD (i + t) 0)),
      numDigit (p.getD (i + x) 0) = true := by
    intro x hx
    exact List.all_eq_true.mp
      (List.all_takeWhile (p := fun t => numDigit (p.getD (i + t) 0))
        (l := List.range (n - i))) x hx
  have hmem : ((List.range (n - i)).takeWhile
      (fun t => numDigit (p.getD (i + t) 0)))[j] ∈
      (List.range (n - i)).takeWhile (fun t => numDigit (p.getD (i + t) 0)) :=
    List.getElem_mem hj
  have hx := hall _ hmem
  have hidx : ((List.range (n - i)).takeWhile
      (fun t => numDigit (p.getD (i + t) 0)))[j] = j := by
    rw [(List.takeWhile_prefix (l := List.range (n - i))
      (p := fun t => numDigit (p.getD (i + t) 0))).getElem hj]
    simp
  rw [hidx] at hx
  exact hx

/-- If every byte of the span is a digit, the run is the whole span. -/
theorem numDigitRun_eq_of_digits (p : List Nat) (n i : Nat)
    (h : ∀ t, t < n - i → numDigit (p.getD (i + t) 0) = true) :
    numDigitRun p n i = n - i := by
  unfold numDigitRun
  have htake : ∀ l : List Nat,
      (∀ x ∈ l, numDigit (p.getD (i + x) 0) = true) →
        l.takeWhile (fun t => numDigit (p.getD (i + t) 0)) = l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
        intro hall
        rw [List.takeWhile_cons_of_pos (p := fun t => numDigit (p.getD (i + t) 0))
          (hall a (by simp))]
        rw [ih (fun x hx => hall x (by simp [hx]))]
  rw [htake (List.range (n - i)) (fun x hx => h x (by simpa using hx)),
    List.length_range]

/-- The run's first step: a digit at the cursor extends the run by one; a
non-digit or the span's end stops it at zero. -/
theorem numDigitRun_cons {p : List Nat} {n i : Nat} (h : i < n) :
    numDigitRun p n i =
      if numDigit (p.getD i 0) = true then 1 + numDigitRun p n (i + 1) else 0 := by
  unfold numDigitRun
  have hm : n - i = (n - (i + 1)) + 1 := by omega
  rw [hm, List.range_succ_eq_map, List.takeWhile_cons, List.takeWhile_map]
  simp only [Nat.add_zero]
  have hpred : ((fun j => numDigit (p.getD (i + j) 0)) ∘ Nat.succ) =
      (fun t => numDigit (p.getD ((i + 1) + t) 0)) := by
    funext t
    simp only [Function.comp_apply]
    have hidx : i + Nat.succ t = (i + 1) + t := by omega
    rw [hidx]
  by_cases hd : numDigit (p.getD i 0) = true
  · rw [if_pos hd, if_pos hd, List.length_cons, List.length_map, hpred]
    omega
  · rw [if_neg hd, if_neg hd]
    rfl



/-! ## The grammar's verdict against the reference lexeme validator -/

/-- The dot byte decides as its logical code does. -/
theorem bytedec_dot {c : Nat} (hc : c < 256) :
    decide (UInt8.ofNat c = (0x2E : UInt8)) = decide (c = 0x2E) := by
  simpa using uint8_decide_ofNat_eq (c := c) (k := 0x2E) hc (by decide)

theorem bytedec_e {c : Nat} (hc : c < 256) :
    decide (UInt8.ofNat c = (0x65 : UInt8)) = decide (c = 0x65) := by
  simpa using uint8_decide_ofNat_eq (c := c) (k := 0x65) hc (by decide)

theorem bytedec_E {c : Nat} (hc : c < 256) :
    decide (UInt8.ofNat c = (0x45 : UInt8)) = decide (c = 0x45) := by
  simpa using uint8_decide_ofNat_eq (c := c) (k := 0x45) hc (by decide)

theorem bytedec_minus {c : Nat} (hc : c < 256) :
    decide (UInt8.ofNat c = (0x2D : UInt8)) = decide (c = 0x2D) := by
  simpa using uint8_decide_ofNat_eq (c := c) (k := 0x2D) hc (by decide)

theorem bytedec_e_or_E {c : Nat} (hc : c < 256) :
    (decide (UInt8.ofNat c = (0x65 : UInt8)) ||
      decide (UInt8.ofNat c = (0x45 : UInt8))) =
      (decide (c = 0x65) || decide (c = 0x45)) := by
  rw [bytedec_e hc, bytedec_E hc]

/-- The fraction step at a non-dot byte is the identity. -/
theorem numFracStep_of_not_dot {p : List Nat} {n j : Nat}
    (h : ¬ (j < n ∧ p.getD j 0 = 0x2E)) : numFracStep p n j = .ok j := by
  unfold numFracStep
  rw [if_neg h]

/-- The fraction step at a dot: the branch body. -/
theorem numFracStep_of_dot {p : List Nat} {n j : Nat} (hj : j < n)
    (hd : p.getD j 0 = 0x2E) :
    numFracStep p n j =
      (if j + 1 ≥ n ∨ numDigit (p.getD (j + 1) 0) = false then .error (j + 1)
       else .ok (j + 1 + numDigitRun p n (j + 1))) := by
  unfold numFracStep
  rw [if_pos ⟨hj, hd⟩]

/-- The exponent step at a non-exponent byte is the identity. -/
theorem numExpStep_of_not_exp {p : List Nat} {n j : Nat}
    (h : ¬ (j < n ∧ (p.getD j 0 = 0x65 ∨ p.getD j 0 = 0x45))) :
    numExpStep p n j = .ok j := by
  unfold numExpStep
  rw [if_neg h]

/-- The exponent step at an `e`/`E` byte, with the sign branch spelled out. -/
theorem numExpStep_of_exp {p : List Nat} {n j : Nat} (hj : j < n)
    (he : p.getD j 0 = 0x65 ∨ p.getD j 0 = 0x45) :
    numExpStep p n j =
      (if j + 1 < n ∧
          (p.getD (j + 1) 0 = 0x2B ∨ p.getD (j + 1) 0 = 0x2D) then
         (if j + 2 ≥ n ∨ numDigit (p.getD (j + 2) 0) = false then .error (j + 2)
          else .ok (j + 2 + numDigitRun p n (j + 2)))
       else
         (if j + 1 ≥ n ∨ numDigit (p.getD (j + 1) 0) = false then .error (j + 1)
          else .ok (j + 1 + numDigitRun p n (j + 1)))) := by
  unfold numExpStep
  rw [if_pos ⟨hj, he⟩]
  by_cases hs : j + 1 < n ∧
      (p.getD (j + 1) 0 = 0x2B ∨ p.getD (j + 1) 0 = 0x2D)
  · rw [if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs]

#print axioms bytedec_dot
#print axioms bytedec_e
#print axioms bytedec_E
#print axioms bytedec_minus
#print axioms bytedec_e_or_E
#print axioms numFracStep_of_not_dot
#print axioms numFracStep_of_dot
#print axioms numExpStep_of_not_exp
#print axioms numExpStep_of_exp

#print axioms numConstituentN
#print axioms numDigit_eq_isDigitB
#print axioms uint8_decide_ofNat_eq
#print axioms numConstituentN_eq
#print axioms numConstituentN_space
#print axioms bytesOf_getElem?_getD
#print axioms numDigitRun_le
#print axioms numDigitRun_spec
#print axioms numDigitRun_eq_of_digits
#print axioms numDigitRun_cons

/-- The digit run is invariant under dropping a prefix. -/
theorem numDigitRun_drop {p : List Nat} {j : Nat} (hj : j ≤ p.length) (t : Nat) :
    numDigitRun (p.drop j) (p.length - j) t = numDigitRun p p.length (j + t) := by
  unfold numDigitRun
  have hgd : ∀ x : Nat, (p.drop j).getD (t + x) 0 = p.getD ((j + t) + x) 0 := by
    intro x
    rw [getD_drop]
    congr 1
    omega
  simp only [hgd]
  rw [show p.length - j - t = p.length - (j + t) by omega]

/-- A zero digit run is an empty list or a non-digit head. -/
theorem numDigitRun_eq_zero {p : List Nat} :
    numDigitRun p p.length 0 = 0 ↔ p = [] ∨ numDigit (p.getD 0 0) = false := by
  cases p with
  | nil => simp [numDigitRun]
  | cons b rest =>
      have h : 0 < (b :: rest).length := by simp
      rw [numDigitRun_cons h]
      cases hd : numDigit ((b :: rest).getD 0 0) <;> simp [hd]

/-- The digit run at a cons splits at its head. -/
theorem numDigitRun_cons_zero (b : Nat) (rest : List Nat) :
    numDigitRun (b :: rest) (b :: rest).length 0 =
      if numDigit b = true then 1 + numDigitRun rest rest.length 0 else 0 := by
  rw [numDigitRun_cons (p := b :: rest) (n := (b :: rest).length) (i := 0) (by simp),
    List.getD_cons_zero]
  by_cases hdigit : numDigit b = true
  · rw [if_pos hdigit, if_pos hdigit]
    have h := numDigitRun_drop (p := b :: rest) (j := 1) (t := 0) (by simp)
    have h2 : numDigitRun (b :: rest) (b :: rest).length (0 + 1) =
        numDigitRun rest rest.length 0 := by
      simpa using h.symm
    rw [h2]
  · rw [if_neg hdigit, if_neg hdigit]

/-- The byte view of the empty list is the empty byte string. -/
theorem bytesOf_nil : bytesOf ([] : List Nat) = (ByteString.empty : Bytes) := by
  apply ByteString.eq_empty_of_data_toList
  rfl

/-- A byte view splits at a below-length index. -/
theorem bytesOf_drop_cons {q : List Nat} {j : Nat} (hj : j < q.length) :
    bytesOf (q.drop j) = UInt8.ofNat (q.getD j 0) +: bytesOf (q.drop (j + 1)) := by
  have hcons : q.drop j = q[j] :: q.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hget : q[j] = q.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp
  rw [hcons, hget, StringBody.bytesOf_cons]

/-- The byte `0x30` decides as its logical code does. -/
theorem bytedec_zero {c : Nat} (hc : c < 256) :
    decide (UInt8.ofNat c = (0x30 : UInt8)) = decide (c = 0x30) := by
  simpa using uint8_decide_ofNat_eq (c := c) (k := 0x30) hc (by decide)

/-- The numeric value of a lossless byte is its logical code. -/
theorem uint8_toNat_ofNat {c : Nat} (hc : c < 256) : (UInt8.ofNat c).toNat = c := by
  show (OfNat.ofNat c : UInt8).toNat = c
  rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by simpa [UInt8.size] using hc)]

/-- `allDigitsB` over a byte view says every logical byte is a digit. -/
theorem allDigitsB_bytesOf {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256) :
    allDigitsB (bytesOf q) = true ↔
      ∀ t, t < q.length → numDigit (q.getD t 0) = true := by
  induction q with
  | nil => simp [bytesOf_nil, allDigitsB_empty]
  | cons b rest ih =>
      have hb : b < 256 := hbytes 0 (by simp)
      rw [StringBody.bytesOf_cons, allDigitsB_cons, Bool.and_eq_true,
        ← numDigit_eq_isDigitB hb,
        ih (fun j hj => by simpa using hbytes (j + 1) (by simp [hj]))]
      constructor
      · rintro ⟨h0, hrest⟩ t ht
        cases t with
        | zero => simpa using h0
        | succ k => simpa using hrest k (by simpa using ht)
      · intro hall
        exact ⟨by simpa using hall 0 (by simp),
          fun k hk => by simpa using hall (k + 1) (by simpa using hk)⟩

/-- `digits1B` over a byte view is nonempty and all digits. -/
theorem digits1B_bytesOf {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256) :
    digits1B (bytesOf q) = true ↔
      0 < q.length ∧ ∀ t, t < q.length → numDigit (q.getD t 0) = true := by
  cases q with
  | nil => simp [bytesOf_nil, digits1B_empty]
  | cons b rest =>
      have hb : b < 256 := hbytes 0 (by simp)
      rw [StringBody.bytesOf_cons, digits1B_cons, Bool.and_eq_true,
        ← numDigit_eq_isDigitB hb,
        allDigitsB_bytesOf (fun j hj => by simpa using hbytes (j + 1) (by simp [hj]))]
      refine ⟨?_, ?_⟩
      · rintro ⟨h0, hrest⟩
        refine ⟨by simp, ?_⟩
        intro t ht
        cases t with
        | zero => simpa using h0
        | succ k => simpa using hrest k (by simpa using ht)
      · rintro ⟨-, hall⟩
        exact ⟨by simpa using hall 0 (by simp),
          fun k hk => by simpa using hall (k + 1) (by simpa using hk)⟩

/-- `digits1B` holds exactly when the digit run reaches the list's end. -/
theorem digits1B_bytesOf_run {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256) :
    digits1B (bytesOf q) = true ↔ 0 < q.length ∧ numDigitRun q q.length 0 = q.length := by
  rw [digits1B_bytesOf hbytes]
  constructor
  · rintro ⟨hpos, hall⟩
    refine ⟨hpos, ?_⟩
    simpa using numDigitRun_eq_of_digits q q.length 0 (fun t ht => by
      have := hall t (by omega)
      simpa using this)
  · rintro ⟨hpos, hrun⟩
    refine ⟨hpos, ?_⟩
    intro t ht
    have hlt : t < numDigitRun q q.length 0 := by omega
    simpa using numDigitRun_spec hlt

/-- The digit prefix of a byte view is the logical digit prefix. -/
theorem takeWhile_bytesOf {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256) :
    (bytesOf q).takeWhile IsDigitB = bytesOf (q.take (numDigitRun q q.length 0)) := by
  induction q with
  | nil => simp [bytesOf_nil, numDigitRun, ByteString.takeWhile_empty]
  | cons b rest ih =>
      have hb : b < 256 := hbytes 0 (by simp)
      have hdec : IsDigitB (UInt8.ofNat b) = numDigit b :=
        (numDigit_eq_isDigitB hb).symm
      rw [StringBody.bytesOf_cons, ByteString.takeWhile_cons, hdec,
        numDigitRun_cons_zero b rest]
      by_cases hdigit : numDigit b = true
      · rw [if_pos hdigit, if_pos hdigit,
          show 1 + numDigitRun rest rest.length 0 =
            numDigitRun rest rest.length 0 + 1 by omega,
          List.take_succ_cons, StringBody.bytesOf_cons,
          ih (fun j hj => by simpa using hbytes (j + 1) (by simp [hj]))]
      · rw [if_neg hdigit, if_neg hdigit, List.take_zero, bytesOf_nil]

/-- The byte after the digit prefix is the logical suffix after the run. -/
theorem dropWhile_bytesOf {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256) :
    (bytesOf q).dropWhile IsDigitB = bytesOf (q.drop (numDigitRun q q.length 0)) := by
  induction q with
  | nil => simp [bytesOf_nil, numDigitRun, ByteString.dropWhile_empty]
  | cons b rest ih =>
      have hb : b < 256 := hbytes 0 (by simp)
      have hdec : IsDigitB (UInt8.ofNat b) = numDigit b :=
        (numDigit_eq_isDigitB hb).symm
      rw [StringBody.bytesOf_cons, ByteString.dropWhile_cons, hdec,
        numDigitRun_cons_zero b rest]
      by_cases hdigit : numDigit b = true
      · rw [if_pos hdigit, if_pos hdigit,
          show 1 + numDigitRun rest rest.length 0 =
            numDigitRun rest rest.length 0 + 1 by omega,
          List.drop_succ_cons,
          ih (fun j hj => by simpa using hbytes (j + 1) (by simp [hj]))]
      · rw [if_neg hdigit, if_neg hdigit, List.drop_zero, StringBody.bytesOf_cons]

/-- The reference's digit prefix test is the logical run's nonemptiness. -/
theorem digits1B_takeWhile_bytesOf {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256) :
    digits1B ((bytesOf q).takeWhile IsDigitB) = true ↔ 0 < numDigitRun q q.length 0 := by
  have hle : numDigitRun q q.length 0 ≤ q.length := numDigitRun_le q q.length 0
  rw [takeWhile_bytesOf (q := q) hbytes]
  have hlen : (q.take (numDigitRun q q.length 0)).length = numDigitRun q q.length 0 := by
    rw [List.length_take]
    omega
  rw [digits1B_bytesOf (q := q.take (numDigitRun q q.length 0)) (fun j hj => by
    have hj' : j < numDigitRun q q.length 0 := by rw [List.length_take] at hj; omega
    rw [getD_take j hj']
    exact hbytes j (by omega))]
  constructor
  · rintro ⟨hpos, -⟩
    rwa [hlen] at hpos
  · intro hpos
    refine ⟨by rwa [hlen], ?_⟩
    intro t ht
    rw [hlen] at ht
    rw [getD_take t ht]
    simpa using numDigitRun_spec ht

/-- The digit-tail branch's decision equals the reference's digit test. -/
theorem digits_step_match {q l : List Nat} {i : Nat}
    (hbytes : ∀ k, k < q.length → q.getD k 0 < 256)
    (hlen : q.length = i + l.length) (hdrop : q.drop i = l) :
    (match (show Except Nat Nat from
             (if i ≥ q.length ∨ numDigit (q.getD i 0) = false then Except.error i
              else Except.ok (i + numDigitRun q q.length i))) with
     | Except.error _ => false
     | Except.ok j2 => decide (j2 = q.length)) = digits1B (bytesOf l) := by
  have hl : ∀ k, k < l.length → l.getD k 0 < 256 := by
    intro k hk
    rw [← hdrop, getD_drop]
    exact hbytes (i + k) (by omega)
  have hrun : numDigitRun q q.length i = numDigitRun l l.length 0 := by
    have h := numDigitRun_drop (p := q) (j := i) (t := 0) (by omega)
    rw [hdrop, show q.length - i = l.length by omega, show i + 0 = i by omega] at h
    exact h.symm
  have hgd : q.getD i 0 = l.getD 0 0 := by
    have h := getD_drop (q := q) (j := i) 0
    rw [hdrop] at h
    simpa using h.symm
  rw [hgd, hrun]
  by_cases hcond : i ≥ q.length ∨ numDigit (l.getD 0 0) = false
  · rw [if_pos hcond]
    dsimp only
    have hnot : digits1B (bytesOf l) = true → False := by
      intro htrue
      obtain ⟨hpos, hall⟩ := (digits1B_bytesOf (q := l) hl).mp htrue
      rcases hcond with h | h
      · omega
      · have h0 := hall 0 hpos
        rw [h0] at h
        exact absurd h (by simp)
    cases hx : digits1B (bytesOf l) with
    | false => rfl
    | true => exact absurd hx hnot
  · rw [if_neg hcond]
    dsimp only
    have hpos : 0 < l.length := by
      rcases Nat.eq_zero_or_pos l.length with h0 | h0
      · exfalso
        apply hcond
        left
        omega
      · exact h0
    have hidx : (i + numDigitRun l l.length 0 = q.length) ↔
        (numDigitRun l l.length 0 = l.length) := by omega
    have hdec : decide (i + numDigitRun l l.length 0 = q.length) =
        decide (numDigitRun l l.length 0 = l.length) := by
      simp only [hidx]
    rw [hdec]
    by_cases hrun2 : numDigitRun l l.length 0 = l.length
    · have htrue : digits1B (bytesOf l) = true :=
        (digits1B_bytesOf_run (q := l) hl).mpr ⟨hpos, hrun2⟩
      rw [show decide (numDigitRun l l.length 0 = l.length) = true by simp [hrun2], htrue]
    · have hfalse : digits1B (bytesOf l) = false := by
        cases hx : digits1B (bytesOf l) with
        | false => rfl
        | true =>
            have hh := (digits1B_bytesOf_run (q := l) hl).mp hx
            exact absurd hh.2 hrun2
      rw [show decide (numDigitRun l l.length 0 = l.length) = false by simp [hrun2], hfalse]

/-- The reference's exponent test at a lossless byte, in logical terms. -/
theorem expB_bytesOf_cons {c : Nat} {bs : Bytes} (hc : c < 256) :
    expB (UInt8.ofNat c +: bs) =
      (if c = 0x2B ∨ c = 0x2D then digits1B bs
       else digits1B (UInt8.ofNat c +: bs)) := by
  by_cases h : c = 0x2B ∨ c = 0x2D
  · have hu : UInt8.ofNat c = 0x2B ∨ UInt8.ofNat c = 0x2D := by
      rcases h with h | h <;> (rw [h]; decide)
    rw [expB_cons, if_pos hu, if_pos h]
  · have hnu : ¬(UInt8.ofNat c = 0x2B ∨ UInt8.ofNat c = 0x2D) := by
      rintro (h1 | h1)
      · exact h (Or.inl ((Reference.ofNat_eq_iff hc (by decide)).mp h1))
      · exact h (Or.inr ((Reference.ofNat_eq_iff hc (by decide)).mp h1))
    rw [expB_cons, if_neg hnu, if_neg h]

/-- The exponent step's decision is the reference's exponent-tail test. -/
theorem numExpStep_match {q : List Nat} {i : Nat}
    (hbytes : ∀ k, k < q.length → q.getD k 0 < 256) (hi : i ≤ q.length) :
    (match numExpStep q q.length i with
     | .error _ => false
     | .ok j2 => decide (j2 = q.length)) = expTailB (bytesOf (q.drop i)) := by
  cases hd : q.drop i with
  | nil =>
      have hieq : i = q.length := by
        have hlen := List.length_drop (l := q) (i := i)
        rw [hd] at hlen
        simp at hlen
        omega
      subst hieq
      rw [numExpStep_of_not_exp (by rintro ⟨h, -⟩; omega)]
      simp only [List.drop_length, bytesOf_nil, expTailB_empty]
      simp
  | cons b rest =>
      have hqlen : q.length = i + (b :: rest).length := by
        have hlen := List.length_drop (l := q) (i := i)
        rw [hd] at hlen
        omega
      have hilt : i < q.length := by simp [hqlen]
      have hgdb : q.getD i 0 = b := by
        have h := getD_drop (q := q) (j := i) 0
        rw [hd] at h
        simpa using h.symm
      have hb : b < 256 := by
        have h := hbytes i hilt
        rwa [hgdb] at h
      simp only [hd, StringBody.bytesOf_cons, expTailB_cons, bytedec_e_or_E hb]
      by_cases hE : q.getD i 0 = 0x65 ∨ q.getD i 0 = 0x45
      · have hetrue : (decide (b = 0x65) || decide (b = 0x45)) = true := by
          have hEb : b = 0x65 ∨ b = 0x45 := by
            rcases hE with h | h
            · exact Or.inl (by rwa [hgdb] at h)
            · exact Or.inr (by rwa [hgdb] at h)
          rcases hEb with h | h <;> simp [h]
        rw [if_pos hetrue]
        rw [numExpStep_of_exp hilt hE]
        rcases rest with _ | ⟨c, cs⟩
        · have hq1 : q.length = i + 1 := by simp at hqlen; omega
          rw [if_neg (by rintro ⟨h, -⟩; omega)]
          rw [if_pos (by left; omega)]
          dsimp only
          rw [bytesOf_nil, expB_empty]
        · have hq2 : q.length = i + 2 + cs.length := by simp at hqlen; omega
          have hgd1 : q.getD (i + 1) 0 = c := by
            have h := getD_drop (q := q) (j := i) 1
            rw [hd] at h
            simpa using h.symm
          have hdrop2 : q.drop (i + 2) = cs := by
            have h := congrArg (fun l => l.drop 2) hd
            simpa [List.drop_drop] using h
          have hc : c < 256 := by
            have h := hbytes (i + 1) (by omega)
            rwa [hgd1] at h
          rw [StringBody.bytesOf_cons, expB_bytesOf_cons hc]
          by_cases hcpm : c = 0x2B ∨ c = 0x2D
          · rw [if_pos hcpm]
            rw [if_pos (show i + 1 < q.length ∧
                (q.getD (i + 1) 0 = 0x2B ∨ q.getD (i + 1) 0 = 0x2D) from
              ⟨by omega, by rwa [hgd1]⟩)]
            exact digits_step_match (q := q) (i := i + 2) (l := cs) hbytes (by omega) hdrop2
          · rw [if_neg hcpm]
            rw [if_neg (show ¬(i + 1 < q.length ∧
                (q.getD (i + 1) 0 = 0x2B ∨ q.getD (i + 1) 0 = 0x2D)) from
              by rintro ⟨-, h⟩; exact hcpm (by rwa [hgd1] at h))]
            have hdrop1 : q.drop (i + 1) = c :: cs := by
              have h := congrArg (fun l => l.drop 1) hd
              simpa [List.drop_drop] using h
            rw [← StringBody.bytesOf_cons]
            exact digits_step_match (q := q) (i := i + 1) (l := c :: cs) hbytes (by
              simp only [List.length_cons]
              omega) hdrop1
      · have hfalse : (decide (b = 0x65) || decide (b = 0x45)) = false := by
          have hEb : ¬(b = 0x65 ∨ b = 0x45) := by
            rw [← hgdb]
            exact hE
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨fun h => hEb (Or.inl h), fun h => hEb (Or.inr h)⟩
        rw [if_neg (by rw [hfalse]; simp)]
        rw [numExpStep_of_not_exp (by rintro ⟨-, h⟩; exact hE h)]
        dsimp only
        simp [show i ≠ q.length by omega]

/-- The grammar tail's Bool is its fraction and exponent decisions. -/
theorem numGrammarTail_fst (q : List Nat) (n j : Nat) :
    (numGrammarTail q n j).1 =
      (match numFracStep q n j with
       | .error _ => false
       | .ok j1 =>
         (match numExpStep q n j1 with
          | .error _ => false
          | .ok j2 => decide (j2 = n))) := by
  unfold numGrammarTail
  cases hf : numFracStep q n j with
  | error e => simp [hf]
  | ok j1 =>
      cases he : numExpStep q n j1 with
      | error e => simp [hf, he]
      | ok j2 => by_cases h : j2 = n <;> simp [hf, he, h]

/-- The grammar's fraction/exponent/end scan from `j` is the reference suffix scan of the
bytes from `j`. The byte bound is not decoration: without it `bytesOf` truncates a high
byte while the grammar reads the code (`numGrammarTail_numSuffixB_byteBound_needed`). -/
theorem numGrammarTail_numSuffixB {q : List Nat} {j : Nat}
    (hbytes : ∀ t, t < q.length → q.getD t 0 < 256) (hj : j ≤ q.length) :
    (numGrammarTail q q.length j).1 = numSuffixB (bytesOf (q.drop j)) := by
  cases hd : q.drop j with
  | nil =>
      have hjeq : j = q.length := by
        have hlen := List.length_drop (l := q) (i := j)
        rw [hd] at hlen
        simp at hlen
        omega
      subst hjeq
      rw [numGrammarTail_fst, numFracStep_of_not_dot (by rintro ⟨h, -⟩; omega)]
      dsimp only
      rw [numExpStep_of_not_exp (by rintro ⟨h, -⟩; omega)]
      simp only [List.drop_length, bytesOf_nil, numSuffixB_empty]
      simp
  | cons b rest =>
      have hqlen : q.length = j + (b :: rest).length := by
        have hlen := List.length_drop (l := q) (i := j)
        rw [hd] at hlen
        omega
      have hilt : j < q.length := by simp [hqlen]
      have hgdb : q.getD j 0 = b := by
        have h := getD_drop (q := q) (j := j) 0
        rw [hd] at h
        simpa using h.symm
      have hb : b < 256 := by
        have h := hbytes j hilt
        rwa [hgdb] at h
      simp only [hd, StringBody.bytesOf_cons, numSuffixB_cons, bytedec_dot hb,
        bytedec_e_or_E hb, numGrammarTail_fst]
      by_cases hb2E : b = 0x2E
      · rw [if_pos (by simp [hb2E])]
        rw [numFracStep_of_dot hilt (by rw [hgdb]; exact hb2E)]
        have hdrop1 : q.drop (j + 1) = rest := by
          have h := congrArg (fun l => l.drop 1) hd
          simpa [List.drop_drop] using h
        have hrestlen : rest.length = q.length - (j + 1) := by
          rw [← hdrop1, List.length_drop]
        have hgd1 : q.getD (j + 1) 0 = rest.getD 0 0 := by
          have h := getD_drop (q := q) (j := j + 1) 0
          rw [hdrop1] at h
          simpa using h.symm
        have hrest : ∀ k, k < rest.length → rest.getD k 0 < 256 := by
          intro k hk
          rw [← hdrop1, getD_drop]
          exact hbytes (j + 1 + k) (by omega)
        by_cases hC : j + 1 ≥ q.length ∨ numDigit (q.getD (j + 1) 0) = false
        · rw [if_pos hC]
          dsimp only
          have hrun0 : numDigitRun rest rest.length 0 = 0 := by
            rw [numDigitRun_eq_zero]
            rcases hC with h | h
            · left
              have : rest.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero this
            · right
              rwa [hgd1] at h
          have hdig : digits1B ((bytesOf rest).takeWhile IsDigitB) = false := by
            cases hx : digits1B ((bytesOf rest).takeWhile IsDigitB) with
            | false => rfl
            | true =>
                exfalso
                have hpos := (digits1B_takeWhile_bytesOf (q := rest) hrest).mp hx
                omega
          rw [hdig]
          simp
        · rw [if_neg hC]
          dsimp only
          have hbounded : j + 1 + numDigitRun q q.length (j + 1) ≤ q.length := by
            have := numDigitRun_le q q.length (j + 1)
            omega
          rw [numExpStep_match hbytes hbounded]
          have hrun1 : numDigitRun q q.length (j + 1) = numDigitRun rest rest.length 0 := by
            have h := numDigitRun_drop (p := q) (j := j + 1) (t := 0) (by omega)
            rw [hdrop1, show q.length - (j + 1) = rest.length by omega,
              show j + 1 + 0 = j + 1 by omega] at h
            exact h.symm
          have hdr : q.drop (j + 1 + numDigitRun rest rest.length 0) =
              rest.drop (numDigitRun rest rest.length 0) := by
            rw [show j + 1 + numDigitRun rest rest.length 0 =
                (j + 1) + numDigitRun rest rest.length 0 by omega,
              ← List.drop_drop, hdrop1]
          have hdig : digits1B ((bytesOf rest).takeWhile IsDigitB) = true := by
            rw [digits1B_takeWhile_bytesOf (q := rest) hrest]
            by_cases hpos : 0 < numDigitRun rest rest.length 0
            · exact hpos
            · exfalso
              have hz : numDigitRun rest rest.length 0 = 0 := by omega
              rcases (numDigitRun_eq_zero).mp hz with hnil | hnd
              · apply hC
                left
                rw [hnil] at hqlen
                simp at hqlen
                omega
              · apply hC
                right
                rwa [hgd1]
          rw [hrun1, hdr, dropWhile_bytesOf (q := rest) hrest,
            hdig, Bool.true_and]
      · rw [if_neg (by simp [hb2E])]
        have hnotdot : ¬ (j < q.length ∧ q.getD j 0 = 0x2E) := by
          rintro ⟨-, h⟩
          exact hb2E (by rwa [hgdb] at h)
        by_cases hbE : b = 0x65 ∨ b = 0x45
        · rw [if_pos (by rcases hbE with h | h <;> simp [h])]
          rw [numFracStep_of_not_dot hnotdot]
          dsimp only
          rw [numExpStep_match hbytes hj]
          simp only [hd, StringBody.bytesOf_cons, expTailB_cons, bytedec_e_or_E hb]
          rw [if_pos (by rcases hbE with h | h <;> simp [h])]
        · have hfalse : (decide (b = 0x65) || decide (b = 0x45)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨fun h => hbE (Or.inl h), fun h => hbE (Or.inr h)⟩
          rw [if_neg (by rw [hfalse]; simp)]
          rw [numFracStep_of_not_dot hnotdot]
          dsimp only
          rw [numExpStep_match hbytes hj]
          simp only [hd, StringBody.bytesOf_cons, expTailB_cons, bytedec_e_or_E hb]
          rw [if_neg (by rw [hfalse]; simp)]

/-! ## Witnesses -/

/-- An accepting logical number run. -/
theorem numGrammarRef_numLexB_witness_accept :
    (numGrammarRef (NumInput.mk false [0x31, 0x32, 0x2E, 0x35, 0x65, 0x33] 6)).1 = true ∧
      numLexB (bytesOf [0x31, 0x32, 0x2E, 0x35, 0x65, 0x33]) = true := by
  decide +kernel

/-- A rejecting logical number run (leading zero). -/
theorem numGrammarRef_numLexB_witness_reject :
    (numGrammarRef (NumInput.mk false [0x30, 0x31] 2)).1 = false ∧
      numLexB (bytesOf [0x30, 0x31]) = false := by
  decide +kernel

/-- The byte bound is not decoration: `UInt8.ofNat` truncates `0x131` to `1`, so
the truncated byte validates while the grammar sees no number start. -/
theorem numGrammarRef_numLexB_byteBound_needed :
    (numGrammarRef (NumInput.mk false [0x131] 1)).1 = false ∧
      numLexB (bytesOf [0x131]) = true := by
  decide +kernel

/-- The tail bridge needs the byte bound too: on `[0x2E, 0x131]` the grammar
rejects at the fraction while the truncated byte view validates. -/
theorem numGrammarTail_numSuffixB_byteBound_needed :
    (numGrammarTail [0x2E, 0x131] 2 0).1 = false ∧
      numSuffixB (bytesOf [0x2E, 0x131]) = true := by
  decide +kernel

/-- The grammar's body decision at `j0` is the reference's body test on the suffix. -/
theorem numGrammarBody_eq_numBodyB {q : List Nat} {j0 : Nat}
    (hbytes : ∀ k, k < q.length → q.getD k 0 < 256) (hJ : j0 < q.length) :
    (if q.getD j0 0 = 0x30 then numGrammarTail q q.length (j0 + 1)
     else if 0x31 ≤ q.getD j0 0 ∧ q.getD j0 0 ≤ 0x39 then
       numGrammarTail q q.length (j0 + numDigitRun q q.length j0)
     else (false, some j0)).1 = numLexB.numBodyB (bytesOf (q.drop j0)) := by
  have hb : q.getD j0 0 < 256 := hbytes j0 hJ
  rw [bytesOf_drop_cons hJ, numLexB.numBodyB_cons, bytedec_zero hb, uint8_toNat_ofNat hb]
  by_cases hzero : q.getD j0 0 = 0x30
  · have hzT : decide (q.getD j0 0 = 0x30) = true := by
      rw [hzero]
      decide +kernel
    rw [if_pos hzero, if_pos hzT]
    exact numGrammarTail_numSuffixB hbytes (by omega)
  · have hzF : decide (q.getD j0 0 = 0x30) = false :=
      decide_eq_false_iff_not.mpr hzero
    rw [if_neg hzero,
      if_neg (show ¬ (decide (q.getD j0 0 = 0x30) = true) from by rw [hzF]; simp)]
    by_cases hdigit : 0x31 ≤ q.getD j0 0 ∧ q.getD j0 0 ≤ 0x39
    · rw [if_pos hdigit, if_pos hdigit]
      have hcons : q.drop j0 = q.getD j0 0 :: q.drop (j0 + 1) := by
        have h := List.drop_eq_getElem_cons hJ
        have hget : q[j0] = q.getD j0 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hJ]
          simp
        rwa [hget] at h
      have hdigitb : numDigit (q.getD j0 0) = true := by
        have h0 : 0x30 ≤ q.getD j0 0 := by omega
        simp only [numDigit, h0, hdigit.2]
        decide +kernel
      have hrunq : numDigitRun q q.length j0 =
          numDigitRun (q.drop j0) (q.drop j0).length 0 := by
        have h := numDigitRun_drop (p := q) (j := j0) (t := 0) (by omega)
        rw [show q.length - j0 = (q.drop j0).length by rw [List.length_drop],
          show j0 + 0 = j0 by omega] at h
        exact h.symm
      have hsplit : numDigitRun (q.drop j0) (q.drop j0).length 0 =
          1 + numDigitRun (q.drop (j0 + 1)) (q.drop (j0 + 1)).length 0 := by
        rw [hcons, numDigitRun_cons_zero, if_pos hdigitb]
      have hidx : j0 + numDigitRun q q.length j0 =
          (j0 + 1) + numDigitRun (q.drop (j0 + 1)) (q.drop (j0 + 1)).length 0 := by
        rw [hrunq, hsplit]
        omega
      have hbounded : j0 + numDigitRun q q.length j0 ≤ q.length := by
        have := numDigitRun_le q q.length j0
        omega
      rw [numGrammarTail_numSuffixB hbytes hbounded]
      rw [dropWhile_bytesOf (q := q.drop (j0 + 1)) (fun k hk => by
        rw [getD_drop]
        exact hbytes (j0 + 1 + k) (by rw [List.length_drop] at hk; omega))]
      rw [hidx, ← List.drop_drop]
    · rw [if_neg hdigit, if_neg hdigit]

/-- **The Bool face of the number lexeme bridge.** The reject index of
`numGrammarRef` has no `numLexB` counterpart and is not claimed. -/
theorem numGrammarRef_bool_eq_numLexB {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256) :
    (numGrammarRef (NumInput.mk false q q.length)).1 = numLexB (bytesOf q) := by
  cases q with
  | nil =>
      rw [bytesOf_nil, numLexB_empty, numLexB.numBodyB_empty]
      unfold numGrammarRef
      simp
  | cons b rest =>
      have hb : b < 256 := hbytes 0 (by simp)
      rw [StringBody.bytesOf_cons, numLexB_cons, bytedec_minus hb]
      unfold numGrammarRef
      dsimp only
      by_cases h0 : 0 < (b :: rest).length ∧ (b :: rest).getD 0 0 = 0x2D
      · have hb2D : b = 0x2D := by simpa using h0.2
        rw [if_pos (show decide (b = 0x2D) = true from by simp [hb2D])]
        rw [if_pos (show 0 < (b :: rest).length ∧
          (b :: rest).getD 0 0 = 0x2D from h0)]
        by_cases h1 : 1 < (b :: rest).length
        · rw [if_pos (show 1 < (b :: rest).length from h1)]
          rw [← show (b :: rest).drop 1 = rest from rfl]
          exact numGrammarBody_eq_numBodyB hbytes (j0 := 1) h1
        · rw [if_neg (show ¬(1 < (b :: rest).length) from h1)]
          have hrest : rest = [] := by
            have : rest.length = 0 := by simpa using h1
            exact List.eq_nil_of_length_eq_zero this
          rw [hrest, bytesOf_nil, numLexB.numBodyB_empty]
      · have hb2D : ¬ b = 0x2D := by
          intro h
          exact h0 ⟨by simp, by rwa [List.getD_cons_zero]⟩
        rw [if_neg (show ¬(decide (b = 0x2D) = true) from by simp [hb2D])]
        rw [if_neg (show ¬(0 < (b :: rest).length ∧
          (b :: rest).getD 0 0 = 0x2D) from h0)]
        rw [if_pos (show 0 < (b :: rest).length from by simp)]
        rw [← StringBody.bytesOf_cons]
        exact numGrammarBody_eq_numBodyB hbytes (j0 := 0) (by simp)

/-! ## An accepted number span consists of constituent bytes -/

/-- Every byte of a byte string is a number constituent. -/
def AllConstituent (bs : Bytes) : Prop := ∀ b, b ∈ bs → NumConstituent b = true

/-- The empty byte string has no bytes. -/
theorem allConstituent_empty : AllConstituent (ByteString.empty : Bytes) := by
  intro b hb
  exact absurd hb (ByteString.not_mem_empty b)

/-- A cons is all constituents exactly when its head and tail are. -/
theorem allConstituent_cons {x : UInt8} {xs : Bytes} :
    AllConstituent (x +: xs) ↔ NumConstituent x = true ∧ AllConstituent xs := by
  constructor
  · intro h
    exact ⟨h x (by rw [ByteString.mem_cons]; exact Or.inl rfl),
      fun b hb => h b (by rw [ByteString.mem_cons]; exact Or.inr hb)⟩
  · rintro ⟨hx, hxs⟩ b hb
    rw [ByteString.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hx
    · exact hxs b hb

/-- An append is all constituents exactly when both halves are. -/
theorem allConstituent_append {a b : Bytes} :
    AllConstituent (a ++ b) ↔ AllConstituent a ∧ AllConstituent b := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (by rw [ByteString.mem_append]; exact Or.inl hx),
      fun x hx => h x (by rw [ByteString.mem_append]; exact Or.inr hx)⟩
  · rintro ⟨ha, hb⟩ x hx
    rw [ByteString.mem_append] at hx
    rcases hx with hx | hx
    · exact ha x hx
    · exact hb x hx

/-- A digit byte is a constituent. -/
theorem numConstituent_of_isDigitB {b : UInt8} (h : IsDigitB b = true) :
    NumConstituent b = true := by
  simp [NumConstituent, h]

/-- A byte in `1`-`9` is a constituent. -/
theorem numConstituent_of_le_digit {b : UInt8} (h1 : 0x31 ≤ b) (h2 : b ≤ 0x39) :
    NumConstituent b = true := by
  have h1' : 0x31 ≤ b.toNat := by simpa using UInt8.le_iff_toNat_le.mp h1
  have h0' : 0x30 ≤ b.toNat := by omega
  have h0 : (0x30 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr h0'
  simp [NumConstituent, IsDigitB, h0, h2]

/-- A digit run is all constituents. -/
theorem digits_allConstituent {bs : Bytes} (h : Digits bs) : AllConstituent bs := by
  induction h with
  | one hb =>
      rw [allConstituent_cons]
      exact ⟨numConstituent_of_isDigitB hb, allConstituent_empty⟩
  | more hb _ ih =>
      rw [allConstituent_cons]
      exact ⟨numConstituent_of_isDigitB hb, ih⟩

/-- A zero-or-more digit tail is all constituents. -/
theorem digits0_allConstituent {bs : Bytes} (h : Digits0 bs) : AllConstituent bs := by
  induction h with
  | nil => exact allConstituent_empty
  | more hb _ ih =>
      rw [allConstituent_cons]
      exact ⟨numConstituent_of_isDigitB hb, ih⟩

/-- The integer part is all constituents. -/
theorem intPart_allConstituent {bs : Bytes} (h : IntPart bs) : AllConstituent bs := by
  cases h with
  | zero =>
      rw [allConstituent_cons]
      exact ⟨by decide +kernel, allConstituent_empty⟩
  | lead h1 h2 hr =>
      rw [allConstituent_cons]
      exact ⟨numConstituent_of_le_digit h1 h2, digits0_allConstituent hr⟩

/-- The exponent part is all constituents. -/
theorem expPart_allConstituent {bs : Bytes} (h : ExpPart bs) : AllConstituent bs := by
  cases h with
  | mk he hs hd =>
      rw [allConstituent_cons, allConstituent_append]
      refine ⟨?_, ?_, digits_allConstituent hd⟩
      · rcases he with rfl | rfl <;> decide +kernel
      · rcases hs with rfl | rfl | rfl
        · exact allConstituent_empty
        · rw [allConstituent_cons]
          exact ⟨by decide +kernel, allConstituent_empty⟩
        · rw [allConstituent_cons]
          exact ⟨by decide +kernel, allConstituent_empty⟩

/-- A number body is all constituents. -/
theorem numBody_allConstituent {bs : Bytes} (h : NumBody bs) : AllConstituent bs := by
  cases h with
  | plain hi => exact intPart_allConstituent hi
  | frac hi hf =>
      rw [allConstituent_append, allConstituent_cons]
      exact ⟨intPart_allConstituent hi, by decide +kernel, digits_allConstituent hf⟩
  | exp hi he =>
      rw [allConstituent_append]
      exact ⟨intPart_allConstituent hi, expPart_allConstituent he⟩
  | fracExp hi hf he =>
      rw [allConstituent_append, allConstituent_append, allConstituent_cons]
      exact ⟨⟨intPart_allConstituent hi, by decide +kernel, digits_allConstituent hf⟩,
        expPart_allConstituent he⟩

/-- An RFC number is all constituents. -/
theorem rfcNumber_allConstituent {bs : Bytes} (h : RfcNumber bs) : AllConstituent bs := by
  cases h with
  | pos hb => exact numBody_allConstituent hb
  | neg hb =>
      rw [allConstituent_cons]
      exact ⟨by decide +kernel, numBody_allConstituent hb⟩

/-- The zero byte is not a number constituent. -/
theorem numConstituentN_zero : numConstituentN 0 = false := by
  decide +kernel

theorem numGrammarRef_accept_constituents {q : List Nat}
    (hbytes : ∀ j, j < q.length → q.getD j 0 < 256)
    (hacc : (numGrammarRef (NumInput.mk false q q.length)).1 = true) :
    ∀ j, j < q.length → numConstituentN (q.getD j 0) = true := by
  intro j hj
  have hlex : numLexB (bytesOf q) = true := by
    rw [← numGrammarRef_bool_eq_numLexB hbytes]
    exact hacc
  have hall := rfcNumber_allConstituent ((numLexB_iff (bytesOf q)).mp hlex)
  have hb : (bytesOf q)[j]? = some (UInt8.ofNat (q.getD j 0)) :=
    bytesOf_getElem?_getD (q := q) (j := j) hj
  have hb' : (bytesOf q).toList[j]? = some (UInt8.ofNat (q.getD j 0)) := by
    rw [ByteString.toList_getElem?_eq_getElem?]
    exact hb
  have hmem : UInt8.ofNat (q.getD j 0) ∈ (bytesOf q).toList := List.mem_of_getElem? hb'
  rw [numConstituentN_eq (hbytes j hj)]
  exact hall _ hmem

/-! ## The number run is the span -/

/-- The run over a byte view whose first `k` bytes are constituents is the prefix. -/
theorem numRun_bytesOf_take {l : List Nat} {k : Nat}
    (hbytes : ∀ j, j < l.length → l.getD j 0 < 256)
    (hk : k ≤ l.length)
    (hall : ∀ j, j < k → numConstituentN (l.getD j 0) = true)
    (hstop : k = l.length ∨ numConstituentN (l.getD k 0) = false) :
    numRun (bytesOf l) = bytesOf (l.take k) := by
  induction l generalizing k with
  | nil =>
      have hk0 : k = 0 := by
        have : k ≤ 0 := by simpa using hk
        omega
      subst hk0
      simp [bytesOf_nil, numRun_empty]
  | cons b rest ih =>
      have hb : b < 256 := hbytes 0 (by simp)
      have hbcons : NumConstituent (UInt8.ofNat b) = numConstituentN b :=
        (numConstituentN_eq hb).symm
      cases k with
      | zero =>
          have hstop0 : numConstituentN b = false := by
            rcases hstop with h | h
            · simp at h
            · simpa using h
          rw [StringBody.bytesOf_cons, numRun_cons,
            if_neg (by rw [hbcons, hstop0]; simp), List.take_zero, bytesOf_nil]
      | succ k' =>
          have hk' : k' ≤ rest.length := by simpa using hk
          have hnum : NumConstituent (UInt8.ofNat b) = true := by
            rw [hbcons]
            exact hall 0 (by omega)
          have hall' : ∀ j, j < k' → numConstituentN (rest.getD j 0) = true := by
            intro j hj
            have := hall (j + 1) (by omega)
            simpa using this
          have hstop' : k' = rest.length ∨
              numConstituentN (rest.getD k' 0) = false := by
            rcases hstop with h | h
            · left; simpa using h
            · right; simpa using h
          rw [StringBody.bytesOf_cons, numRun_cons, if_pos hnum, List.take_succ_cons,
            StringBody.bytesOf_cons,
            ih (fun j hj => by simpa using hbytes (j + 1) (by simp [hj])) hk' hall' hstop']

/-- The reference run at a position is the logical slice up to the stop. -/
theorem numRunFrom_eq_span {doc : List Nat} {n p ee : Nat}
    (hbytes : ∀ j, j < n → doc.getD j 0 < 256)
    (hp : p ≤ ee) (heen : ee ≤ n)
    (hall : ∀ j, p ≤ j → j < ee → numConstituentN (doc.getD j 0) = true)
    (hstop : ee = n ∨ numConstituentN (doc.getD ee 0) = false) :
    numRunFrom (docView doc n) p = bytesOf ((doc.drop p).take (ee - p)) := by
  have hge : ∀ j, doc.length ≤ j → doc.getD j 0 = 0 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj)]
  by_cases hplen : p < doc.length
  · have hee : ee ≤ doc.length := by
      by_cases h : ee ≤ doc.length
      · exact h
      · exfalso
        have hlt : doc.length < ee := by omega
        have hmem := hall doc.length (by omega) hlt
        rw [hge doc.length (by omega), numConstituentN_zero] at hmem
        exact absurd hmem (by simp)
    have hview : ((doc.take n).drop p).length = min n doc.length - p := by
      rw [List.length_drop, List.length_take]
    have hbytes_view : ∀ j, j < ((doc.take n).drop p).length →
        ((doc.take n).drop p).getD j 0 < 256 := by
      intro j hj
      have hjn : p + j < n := by
        rw [hview] at hj
        have := Nat.min_le_left n doc.length
        omega
      rw [getD_drop, getD_take (p + j) hjn]
      exact hbytes (p + j) (by omega)
    have hk' : ee - p ≤ ((doc.take n).drop p).length := by
      rw [hview]
      have := Nat.min_le_left n doc.length
      omega
    have hall' : ∀ j, j < ee - p →
        numConstituentN (((doc.take n).drop p).getD j 0) = true := by
      intro j hj
      have hjn : p + j < n := by
        have := Nat.min_le_left n doc.length
        omega
      rw [getD_drop, getD_take (p + j) hjn]
      exact hall (p + j) (by omega) (by omega)
    have hstop' : ee - p = ((doc.take n).drop p).length ∨
        numConstituentN (((doc.take n).drop p).getD (ee - p) 0) = false := by
      rcases hstop with h | h
      · left
        rw [hview, h]
        have hnd : n ≤ doc.length := by omega
        rw [Nat.min_eq_left hnd]
      · by_cases heq : ee - p = ((doc.take n).drop p).length
        · left; exact heq
        · right
          have hlt : ee - p < ((doc.take n).drop p).length := by omega
          have hjn : p + (ee - p) < n := by
            rw [hview] at hlt
            have := Nat.min_le_left n doc.length
            omega
          rw [getD_drop, getD_take (p + (ee - p)) hjn,
            show p + (ee - p) = ee by omega]
          exact h
    rw [numRunFrom_eq, show docView doc n = bytesOf (doc.take n) from rfl,
      StringBody.bytesOf_drop]
    have htake : ((doc.take n).drop p).take (ee - p) =
        (doc.drop p).take (ee - p) := by
      rw [List.drop_take, List.take_take]
      congr 1
      omega
    rw [← htake]
    exact numRun_bytesOf_take hbytes_view hk' hall' hstop'
  · have hdrop : (docView doc n).drop p = (ByteString.empty : Bytes) := by
      rw [show docView doc n = bytesOf (doc.take n) from rfl, StringBody.bytesOf_drop]
      have hnil : (doc.take n).drop p = [] := by
        rw [List.drop_eq_nil_of_le]
        rw [List.length_take]
        omega
      rw [hnil, bytesOf_nil]
    have hdrop2 : (doc.drop p).take (ee - p) = [] := by
      rw [List.drop_eq_nil_of_le (by omega)]
      exact List.take_nil
    rw [numRunFrom_eq, hdrop, numRun_empty, hdrop2, bytesOf_nil]

/-- The number-run endpoint on a constituent span is the span's end. -/
theorem numRunStop_eq_of_span {doc : List Nat} {n p ee : Nat}
    (hbytes : ∀ j, j < n → doc.getD j 0 < 256)
    (hp : p ≤ ee) (heen : ee ≤ n)
    (hall : ∀ j, p ≤ j → j < ee → numConstituentN (doc.getD j 0) = true)
    (hstop : ee = n ∨ numConstituentN (doc.getD ee 0) = false) :
    numRunStop doc n p = ee := by
  have hge : ∀ j, doc.length ≤ j → doc.getD j 0 = 0 := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj)]
  by_cases hplen : p < doc.length
  · have hee : ee ≤ doc.length := by
      by_cases h : ee ≤ doc.length
      · exact h
      · exfalso
        have hlt : doc.length < ee := by omega
        have hmem := hall doc.length (by omega) hlt
        rw [hge doc.length (by omega), numConstituentN_zero] at hmem
        exact absurd hmem (by simp)
    unfold numRunStop
    rw [numRunFrom_eq_span hbytes hp heen hall hstop, Reference.bytesOf_length,
      List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega : ee - p ≤ doc.length - p)]
    omega
  · by_cases hpe : p = ee
    · have hdrop : (docView doc n).drop p = (ByteString.empty : Bytes) := by
        rw [show docView doc n = bytesOf (doc.take n) from rfl, StringBody.bytesOf_drop]
        have hnil : (doc.take n).drop p = [] := by
          rw [List.drop_eq_nil_of_le]
          rw [List.length_take]
          omega
        rw [hnil, bytesOf_nil]
      unfold numRunStop
      rw [numRunFrom_eq, hdrop, numRun_empty, ByteString.length_empty]
      omega
    · exfalso
      have hlt : p < ee := by omega
      have hmem := hall p (by omega) hlt
      rw [hge p (by omega), numConstituentN_zero] at hmem
      exact absurd hmem (by simp)

/-! ## The scalar end and the number-run end -/

/-- The digit run from `j` stays inside the list. -/
theorem numDigitRun_le_length {q : List Nat} {n j : Nat} (hj : j ≤ q.length) :
    numDigitRun q n j ≤ q.length - j := by
  have key : ∀ m, ∀ j, q.length - j = m → numDigitRun q n j ≤ q.length - j := by
    intro m
    induction m with
    | zero =>
        intro j hm
        have hge : q.length ≤ j := by omega
        have hzero : numDigitRun q n j = 0 := by
          by_cases hjn : j < n
          · rw [numDigitRun_cons hjn]
            have h0 : q.getD j 0 = 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            have hnd : numDigit 0 = false := by decide +kernel
            rw [h0, hnd]
            simp
          · have hsub : n - j = 0 := by omega
            rw [numDigitRun, hsub]
            simp
        rw [hzero]
        omega
    | succ m ih =>
        intro j hm
        by_cases hjn : j < n
        · rw [numDigitRun_cons hjn]
          by_cases hd : numDigit (q.getD j 0) = true
          · rw [if_pos hd]
            have hlt : j < q.length := by omega
            have hm' : q.length - (j + 1) = m := by omega
            have := ih (j + 1) hm'
            omega
          · rw [if_neg hd]
            omega
        · have hsub : n - j = 0 := by omega
          rw [numDigitRun, hsub]
          simp
  exact key (q.length - j) j rfl

/-- The fraction step never leaves the list. -/
theorem numFracStep_le {p : List Nat} {n j j1 : Nat} (hj : j ≤ p.length)
    (h : numFracStep p n j = .ok j1) : j1 ≤ p.length := by
  by_cases hcond : j < n ∧ p.getD j 0 = 0x2E
  · rw [numFracStep_of_dot hcond.1 hcond.2] at h
    by_cases herr : j + 1 ≥ n ∨ numDigit (p.getD (j + 1) 0) = false
    · rw [if_pos herr] at h
      cases h
    · rw [if_neg herr] at h
      have hk : j + 1 + numDigitRun p n (j + 1) = j1 := by
        rw [Except.ok.injEq] at h
        exact h
      have hlt : j < p.length := by
        by_cases hh : j < p.length
        · exact hh
        · have hle : p.length ≤ j := by omega
          have hz : p.getD j 0 = 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
            try simp
          rw [hz] at hcond
          exact absurd hcond.2 (by decide +kernel)
      have hrun := numDigitRun_le_length (q := p) (n := n) (j := j + 1) (by omega)
      rw [← hk]
      omega
  · rw [numFracStep_of_not_dot hcond] at h
    injection h with hk
    omega

/-- The exponent step never leaves the list. -/
theorem numExpStep_le {p : List Nat} {n j j1 : Nat} (hj : j ≤ p.length)
    (h : numExpStep p n j = .ok j1) : j1 ≤ p.length := by
  by_cases hcond : j < n ∧ (p.getD j 0 = 0x65 ∨ p.getD j 0 = 0x45)
  · rw [numExpStep_of_exp hcond.1 hcond.2] at h
    by_cases hs : j + 1 < n ∧ (p.getD (j + 1) 0 = 0x2B ∨ p.getD (j + 1) 0 = 0x2D)
    · rw [if_pos hs] at h
      by_cases herr : j + 2 ≥ n ∨ numDigit (p.getD (j + 2) 0) = false
      · rw [if_pos herr] at h
        cases h
      · rw [if_neg herr] at h
        have hk : j + 2 + numDigitRun p n (j + 2) = j1 := by
          rw [Except.ok.injEq] at h
          exact h
        have hlt : j + 1 < p.length := by
          by_cases hh : j + 1 < p.length
          · exact hh
          · have hle : p.length ≤ j + 1 := by omega
            have hz : p.getD (j + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
              try simp
            rw [hz] at hs
            rcases hs.2 with h' | h' <;> exact absurd h' (by decide +kernel)
        have hrun := numDigitRun_le_length (q := p) (n := n) (j := j + 2) (by omega)
        rw [← hk]
        omega
    · rw [if_neg hs] at h
      by_cases herr : j + 1 ≥ n ∨ numDigit (p.getD (j + 1) 0) = false
      · rw [if_pos herr] at h
        cases h
      · rw [if_neg herr] at h
        have hk : j + 1 + numDigitRun p n (j + 1) = j1 := by
          rw [Except.ok.injEq] at h
          exact h
        have hdigit : numDigit (p.getD (j + 1) 0) = true := by
          cases hd : numDigit (p.getD (j + 1) 0) with
          | true => rfl
          | false => exact absurd (Or.inr hd) herr
        have hlt : j + 1 < p.length := by
          by_cases hh : j + 1 < p.length
          · exact hh
          · have hle : p.length ≤ j + 1 := by omega
            have hz : p.getD (j + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
              try simp
            rw [hz] at hdigit
            have hnd : numDigit 0 = false := by decide +kernel
            rw [hnd] at hdigit
            cases hdigit
        have hrun := numDigitRun_le_length (q := p) (n := n) (j := j + 1) (by omega)
        rw [← hk]
        omega
  · rw [numExpStep_of_not_exp hcond] at h
    injection h with hk
    omega

/-- An accepting grammar tail does not scan past the list's end. -/
theorem numGrammarTail_le {p : List Nat} {n j : Nat} (hj : j ≤ p.length)
    (h : (numGrammarTail p n j).1 = true) : n ≤ p.length := by
  have hfst := numGrammarTail_fst p n j
  rw [h] at hfst
  cases hfs : numFracStep p n j with
  | error e =>
      simp only [hfs] at hfst
      simp at hfst
  | ok j1 =>
      cases hes : numExpStep p n j1 with
      | error e =>
          simp only [hfs, hes] at hfst
          simp at hfst
      | ok j2 =>
          simp only [hfs, hes] at hfst
          have hjn : j2 = n := by
            have h' := hfst
            simpa using h'
          have hj1 : j1 ≤ p.length := numFracStep_le hj hfs
          have hj2 : j2 ≤ p.length := numExpStep_le hj1 hes
          omega

/-- Accepting the grammar forces the declared length inside the list. -/
theorem numGrammarRef_accept_le_length {q : List Nat} {n : Nat}
    (hacc : (numGrammarRef (NumInput.mk false q n)).1 = true) :
    n ≤ q.length := by
  unfold numGrammarRef at hacc
  try dsimp only at hacc
  by_cases h0 : 0 < n ∧ q.getD 0 0 = 0x2D
  · rw [if_pos h0] at hacc
    by_cases Hg : 1 < n
    · rw [if_pos Hg] at hacc
      by_cases hz : q.getD 1 0 = 0x30
      · rw [if_pos hz] at hacc
        have hstart : 2 ≤ q.length := by
          by_cases hh : 1 < q.length
          · omega
          · have hle : q.length ≤ 1 := by omega
            have hzero : q.getD 1 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
              try simp
            rw [hzero] at hz
            exact absurd hz (by decide +kernel)
        exact numGrammarTail_le hstart hacc
      · rw [if_neg hz] at hacc
        by_cases hd : 0x31 ≤ q.getD 1 0 ∧ q.getD 1 0 ≤ 0x39
        · rw [if_pos hd] at hacc
          have hone : 1 ≤ q.length := by
            by_cases hh : 1 < q.length
            · omega
            · have hle : q.length ≤ 1 := by omega
              have hzero : q.getD 1 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
                try simp
              rw [hzero] at hd
              exact absurd hd.1 (by decide +kernel)
          have hstart : 1 + numDigitRun q n 1 ≤ q.length := by
            have := numDigitRun_le_length (q := q) (n := n) (j := 1) hone
            omega
          exact numGrammarTail_le hstart hacc
        · rw [if_neg hd] at hacc
          simp at hacc
    · rw [if_neg Hg] at hacc
      simp at hacc
  · rw [if_neg h0] at hacc
    by_cases Hg : 0 < n
    · rw [if_pos Hg] at hacc
      by_cases hz : q.getD 0 0 = 0x30
      · rw [if_pos hz] at hacc
        have hstart : 1 ≤ q.length := by
          by_cases hh : 0 < q.length
          · omega
          · have hle : q.length ≤ 0 := by omega
            have hzero : q.getD 0 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
              try simp
            rw [hzero] at hz
            exact absurd hz (by decide +kernel)
        exact numGrammarTail_le hstart hacc
      · rw [if_neg hz] at hacc
        by_cases hd : 0x31 ≤ q.getD 0 0 ∧ q.getD 0 0 ≤ 0x39
        · rw [if_pos hd] at hacc
          have hstart : 0 + numDigitRun q n 0 ≤ q.length := by
            have := numDigitRun_le_length (q := q) (n := n) (j := 0) (by omega)
            omega
          exact numGrammarTail_le hstart hacc
        · rw [if_neg hd] at hacc
          simp at hacc
    · rw [if_neg Hg] at hacc
      simp at hacc

/-- The scalar end lies between the start and the entry. -/
theorem scalarEnd_bounds {s : PhaseState} {p ip : Nat} (hp : p < ip) :
    p ≤ scalarEnd s p ip ∧ scalarEnd s p ip ≤ ip := by
  unfold scalarEnd
  by_cases h1 : ip > p ∧ (isWsSpace (s.doc.getD (ip - 1) 0) = false)
  · rw [if_pos h1]
    exact ⟨by omega, by omega⟩
  · rw [if_neg h1]
    rw [if_pos hp]
    have hfind : ∀ k, (List.range (ip - p)).findSome?
        (fun j => if isWsSpace (s.doc.getD (p + j) 0) = true then some (p + j) else none) =
        some k → p ≤ k ∧ k ≤ ip := by
      intro k hk
      obtain ⟨l1, a, l2, hm, hfa, -⟩ := List.findSome?_eq_some_iff.mp hk
      have hamem : a ∈ List.range (ip - p) := by
        rw [hm]
        simp
      have halt : a < ip - p := List.mem_range.mp hamem
      by_cases hws : isWsSpace (s.doc.getD (p + a) 0) = true
      · rw [if_pos hws] at hfa
        injection hfa with hk'
        rw [← hk']
        constructor <;> omega
      · rw [if_neg hws] at hfa
        cases hfa
    cases hf : (List.range (ip - p)).findSome?
        (fun j => if isWsSpace (s.doc.getD (p + j) 0) = true then some (p + j) else none) with
    | none =>
        simp only [Option.getD_none]
        exact ⟨by omega, by omega⟩
    | some k =>
        simp only [Option.getD_some]
        exact hfind k hf

/-- When the gap scan stops before the entry, the stop byte is whitespace, so it is
not a number constituent. -/
theorem numConstituentN_scalarEnd_false_of_lt {s : PhaseState} {p ip : Nat}
    (hp : p < ip) (hlt : scalarEnd s p ip < ip) :
    numConstituentN (s.doc.getD (scalarEnd s p ip) 0) = false := by
  unfold scalarEnd at hlt ⊢
  by_cases h1 : ip > p ∧ (isWsSpace (s.doc.getD (ip - 1) 0) = false)
  · rw [if_pos h1] at hlt
    omega
  · rw [if_neg h1] at hlt ⊢
    rw [if_pos hp] at hlt ⊢
    cases hf : (List.range (ip - p)).findSome?
        (fun j => if isWsSpace (s.doc.getD (p + j) 0) = true then some (p + j) else none) with
    | none =>
        rw [hf] at hlt
        simp only [Option.getD_none] at hlt
        omega
    | some k =>
        rw [hf] at hlt
        simp only [Option.getD_some] at hlt ⊢
        obtain ⟨l1, a, l2, hm, hfa, -⟩ := List.findSome?_eq_some_iff.mp hf
        by_cases hws : isWsSpace (s.doc.getD (p + a) 0) = true
        · rw [if_pos hws] at hfa
          injection hfa with hk'
          rw [← hk']
          exact numConstituentN_space hws
        · rw [if_neg hws] at hfa
          cases hfa

/-- **The sharp relation.** On grammar acceptance of the span the model validates, the
model's scalar end is the reference's number-run end, provided the run really stops
there. `hstop` is required exactly when `scalarEnd = ip < n`; when `scalarEnd < ip` the gap
scan has stopped on a whitespace byte and `hstop` follows
(`numConstituentN_scalarEnd_false_of_lt`). -/
theorem scalarEnd_eq_numRunStop {s : PhaseState} {n p ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hp : p < ip) (hip : ip ≤ n)
    (hacc : (numGrammarRef (NumInput.mk false
      ((s.doc.drop p).take (scalarEnd s p ip - p))
      (scalarEnd s p ip - p))).1 = true)
    (hstop : scalarEnd s p ip = n ∨
      numConstituentN (s.doc.getD (scalarEnd s p ip) 0) = false) :
    scalarEnd s p ip = numRunStop s.doc n p := by
  have hbounds := scalarEnd_bounds (s := s) hp
  have hpe : p ≤ scalarEnd s p ip := hbounds.1
  have hee_ip : scalarEnd s p ip ≤ ip := hbounds.2
  have hee_n : scalarEnd s p ip ≤ n := by omega
  by_cases hplen : p < s.doc.length
  · have hee_doc : scalarEnd s p ip ≤ s.doc.length := by
      have hac := numGrammarRef_accept_le_length hacc
      rw [List.length_take, List.length_drop] at hac
      have := Nat.min_le_right (scalarEnd s p ip - p) (s.doc.length - p)
      omega
    have hspanlen : ((s.doc.drop p).take (scalarEnd s p ip - p)).length =
        scalarEnd s p ip - p := by
      rw [List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega : scalarEnd s p ip - p ≤ s.doc.length - p)]
    have hacc' : (numGrammarRef (NumInput.mk false
        ((s.doc.drop p).take (scalarEnd s p ip - p))
        ((s.doc.drop p).take (scalarEnd s p ip - p)).length)).1 = true := by
      rw [hspanlen]
      exact hacc
    have hbytes_span : ∀ j, j < ((s.doc.drop p).take (scalarEnd s p ip - p)).length →
        ((s.doc.drop p).take (scalarEnd s p ip - p)).getD j 0 < 256 := by
      intro j hj
      rw [hspanlen] at hj
      rw [getD_take j (by omega), getD_drop]
      exact hbytes (p + j) (by omega)
    have hall : ∀ j, p ≤ j → j < scalarEnd s p ip →
        numConstituentN (s.doc.getD j 0) = true := by
      intro j hpj hj
      have hconst := numGrammarRef_accept_constituents hbytes_span hacc' (j - p) (by omega)
      have hgd : ((s.doc.drop p).take (scalarEnd s p ip - p)).getD (j - p) 0 =
          s.doc.getD j 0 := by
        rw [getD_take (j - p) (by omega), getD_drop]
        congr 1
        omega
      rwa [hgd] at hconst
    exact (numRunStop_eq_of_span (n := n) (p := p) (ee := scalarEnd s p ip)
      hbytes hpe hee_n hall hstop).symm
  · have hee_zero : scalarEnd s p ip - p = 0 := by
      have hac := numGrammarRef_accept_le_length hacc
      rw [List.length_take, List.length_drop] at hac
      have hz : s.doc.length - p = 0 := by omega
      rw [hz] at hac
      simp at hac
      exact hac
    have hee_eq : scalarEnd s p ip = p := by omega
    have hdrop : (docView s.doc n).drop p = (ByteString.empty : Bytes) := by
      rw [show docView s.doc n = bytesOf (s.doc.take n) from rfl, StringBody.bytesOf_drop]
      have hnil : (s.doc.take n).drop p = [] := by
        rw [List.drop_eq_nil_of_le]
        rw [List.length_take]
        omega
      rw [hnil, bytesOf_nil]
    unfold numRunStop
    rw [numRunFrom_eq, hdrop, numRun_empty, ByteString.length_empty]
    omega

/-- The scalar leaf's span and acceptance facts together: what the value simulation
needs from a number scalar. -/
theorem numLexB_numRunFrom_of_grammar_accept {s : PhaseState} {n p ip : Nat}
    (hbytes : ∀ j, j < n → s.doc.getD j 0 < 256)
    (hp : p < ip) (hip : ip ≤ n)
    (hacc : (numGrammarRef (NumInput.mk false
      ((s.doc.drop p).take (scalarEnd s p ip - p))
      (scalarEnd s p ip - p))).1 = true)
    (hstop : scalarEnd s p ip = n ∨
      numConstituentN (s.doc.getD (scalarEnd s p ip) 0) = false) :
    numLexB (numRunFrom (docView s.doc n) p) = true := by
  have hbounds := scalarEnd_bounds (s := s) hp
  have hpe : p ≤ scalarEnd s p ip := hbounds.1
  have hee_ip : scalarEnd s p ip ≤ ip := hbounds.2
  have hee_n : scalarEnd s p ip ≤ n := by omega
  by_cases hplen : p < s.doc.length
  · have hee_doc : scalarEnd s p ip ≤ s.doc.length := by
      have hac := numGrammarRef_accept_le_length hacc
      rw [List.length_take, List.length_drop] at hac
      have := Nat.min_le_right (scalarEnd s p ip - p) (s.doc.length - p)
      omega
    have hspanlen : ((s.doc.drop p).take (scalarEnd s p ip - p)).length =
        scalarEnd s p ip - p := by
      rw [List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega : scalarEnd s p ip - p ≤ s.doc.length - p)]
    have hacc' : (numGrammarRef (NumInput.mk false
        ((s.doc.drop p).take (scalarEnd s p ip - p))
        ((s.doc.drop p).take (scalarEnd s p ip - p)).length)).1 = true := by
      rw [hspanlen]
      exact hacc
    have hbytes_span : ∀ j, j < ((s.doc.drop p).take (scalarEnd s p ip - p)).length →
        ((s.doc.drop p).take (scalarEnd s p ip - p)).getD j 0 < 256 := by
      intro j hj
      rw [hspanlen] at hj
      rw [getD_take j (by omega), getD_drop]
      exact hbytes (p + j) (by omega)
    have hall : ∀ j, p ≤ j → j < scalarEnd s p ip →
        numConstituentN (s.doc.getD j 0) = true := by
      intro j hpj hj
      have hconst := numGrammarRef_accept_constituents hbytes_span hacc' (j - p) (by omega)
      have hgd : ((s.doc.drop p).take (scalarEnd s p ip - p)).getD (j - p) 0 =
          s.doc.getD j 0 := by
        rw [getD_take (j - p) (by omega), getD_drop]
        congr 1
        omega
      rwa [hgd] at hconst
    have hspan := numRunFrom_eq_span hbytes hpe hee_n hall hstop
    rw [hspan]
    rw [← numGrammarRef_bool_eq_numLexB hbytes_span]
    exact hacc'
  · exfalso
    have hee_zero : scalarEnd s p ip - p = 0 := by
      have hac := numGrammarRef_accept_le_length hacc
      rw [List.length_take, List.length_drop] at hac
      have hz : s.doc.length - p = 0 := by omega
      rw [hz] at hac
      simp at hac
      exact hac
    have hq : ((s.doc.drop p).take (scalarEnd s p ip - p)) = [] := by
      rw [List.drop_eq_nil_of_le (by omega)]
      simp
    rw [hq, hee_zero] at hacc
    simp [numGrammarRef] at hacc

/-! ## Span witnesses -/

/-- The `1x` document: the model's scalar end is the entry, the run stops at `x`. -/
def xWitnessState : PhaseState :=
  { doc := [0x31, 0x78], win := [0x31, 0x78], scratch := [], tape := [], count := 0,
    capacity := 0, anyHi := false, error := none, refusal := none }

/-- The `12` document: the caller's entry splits the run. -/
def yWitnessState : PhaseState :=
  { doc := [0x31, 0x32], win := [0x31, 0x32], scratch := [], tape := [], count := 0,
    capacity := 0, anyHi := false, error := none, refusal := none }

/-- The `1 ` document: the run stops at the whitespace, matching the scalar end. -/
def zWitnessState : PhaseState :=
  { doc := [0x31, 0x20], win := [0x31, 0x20], scratch := [], tape := [], count := 0,
    capacity := 0, anyHi := false, error := none, refusal := none }

/-- The unconditional equality is false: on `1x` the model's scalar end is the next entry
(the byte before it is not whitespace) while the reference's number run stops at `x`. -/
theorem scalarEnd_ne_numRunStop_1x :
    scalarEnd xWitnessState 0 2 = 2 ∧ numRunStop [0x31, 0x78] 2 0 = 1 := by
  decide +kernel

/-- The stop hypothesis is not removable: on `12` with `p = 0`, `ip = 1` the span `1`
is accepted, `scalarEnd = 1`, the byte at `1` is a constituent, and
`numRunStop = 2`. (The caller's `ip` here is not a producer entry, which is why this
configuration cannot arise on `CoveredPre`; the witness shows only that the theorem needs
the hypothesis.) -/
theorem scalarEnd_stopHypothesis_needed :
    scalarEnd yWitnessState 0 1 = 1 ∧ numRunStop [0x31, 0x32] 2 0 = 2 ∧
      numConstituentN (yWitnessState.doc.getD 1 0) = true ∧
      (numGrammarRef (NumInput.mk false [0x31] 1)).1 = true := by
  decide +kernel

/-- The sharp relation applied to a positive instance: `1 ` ends at the whitespace on
both sides. -/
theorem scalarEnd_numRunStop_witness :
    scalarEnd zWitnessState 0 2 = numRunStop zWitnessState.doc 2 0 := by
  have h1 : scalarEnd zWitnessState 0 2 = 1 := by decide +kernel
  have h2 : numRunStop zWitnessState.doc 2 0 = 1 := by decide +kernel
  rw [h1, h2]

#print axioms numDigitRun_drop
#print axioms numDigitRun_eq_zero
#print axioms numDigitRun_cons_zero
#print axioms bytesOf_nil
#print axioms bytesOf_drop_cons
#print axioms bytedec_zero
#print axioms uint8_toNat_ofNat
#print axioms allDigitsB_bytesOf
#print axioms digits1B_bytesOf
#print axioms digits1B_bytesOf_run
#print axioms takeWhile_bytesOf
#print axioms dropWhile_bytesOf
#print axioms digits1B_takeWhile_bytesOf
#print axioms digits_step_match
#print axioms expB_bytesOf_cons
#print axioms numExpStep_match
#print axioms numGrammarTail_fst
#print axioms numGrammarTail_numSuffixB
#print axioms numGrammarRef_numLexB_witness_accept
#print axioms numGrammarRef_numLexB_witness_reject
#print axioms numGrammarRef_numLexB_byteBound_needed
#print axioms numGrammarTail_numSuffixB_byteBound_needed
#print axioms numGrammarBody_eq_numBodyB
#print axioms numGrammarRef_bool_eq_numLexB
#print axioms AllConstituent
#print axioms allConstituent_empty
#print axioms allConstituent_cons
#print axioms allConstituent_append
#print axioms numConstituent_of_isDigitB
#print axioms numConstituent_of_le_digit
#print axioms digits_allConstituent
#print axioms digits0_allConstituent
#print axioms intPart_allConstituent
#print axioms expPart_allConstituent
#print axioms numBody_allConstituent
#print axioms rfcNumber_allConstituent
#print axioms numConstituentN_zero
#print axioms numGrammarRef_accept_constituents
#print axioms numRun_bytesOf_take
#print axioms numRunFrom_eq_span
#print axioms numRunStop_eq_of_span
#print axioms numDigitRun_le_length
#print axioms numFracStep_le
#print axioms numExpStep_le
#print axioms numGrammarTail_le
#print axioms numGrammarRef_accept_le_length
#print axioms scalarEnd_bounds
#print axioms numConstituentN_scalarEnd_false_of_lt
#print axioms scalarEnd_eq_numRunStop
#print axioms numLexB_numRunFrom_of_grammar_accept
#print axioms xWitnessState
#print axioms yWitnessState
#print axioms zWitnessState
#print axioms scalarEnd_ne_numRunStop_1x
#print axioms scalarEnd_stopHypothesis_needed
#print axioms scalarEnd_numRunStop_witness

end Zjson.ParserProof.ReferenceFull

