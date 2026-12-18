/-
The source-encoded `sink.numGrammar` slice: the exact pinned source text, its
Z0 program encoding, and the program's well-formedness and denotation.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset
open Zjson.Core (PtrDesc)
open Zjson.Semantics.Model

private abbrev s100 : Span := ⟨0, 100⟩

/-! ## Source model -/

/-- A byte test for decimal digits `'0'..'9'`. -/
def ngIsDigit (b : UInt8) : Bool :=
  decide (0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39)

/-- A byte test for nonzero decimal digits `'1'..'9'`. -/
def ngIsNonzeroDigit (b : UInt8) : Bool :=
  decide (0x31 ≤ b.toNat ∧ b.toNat ≤ 0x39)

/-- A byte test for `'-'`. -/
def ngIsMinus (b : UInt8) : Bool :=
  decide (b.toNat = 0x2D)

/-- A byte test for `'+'`. -/
def ngIsPlus (b : UInt8) : Bool :=
  decide (b.toNat = 0x2B)

/-- A byte test for an exponent sign. -/
def ngIsSign (b : UInt8) : Bool :=
  ngIsPlus b || ngIsMinus b

/-- A byte test for `'0'`. -/
def ngIsZero (b : UInt8) : Bool :=
  decide (b.toNat = 0x30)

/-- A byte test for `'.'`. -/
def ngIsDot (b : UInt8) : Bool :=
  decide (b.toNat = 0x2E)

/-- A byte test for an exponent marker `'e'` or `'E'`. -/
def ngIsExp (b : UInt8) : Bool :=
  decide (b.toNat = 0x65 ∨ b.toNat = 0x45)

/-- The binary number whose bit `j` is `f j`. -/
def ngSumMask (f : Nat → Bool) (k : Nat) : Nat :=
  ((List.range k).map fun j => if f j then 2 ^ j else 0).sum

/-- Whether lane `j` at offset `off` is a decimal digit. -/
def ngLaneDigit (pbytes : Nat → UInt8) (off j : Nat) : Bool :=
  ngIsDigit (pbytes (off + j))

/-- The 16-lane trailing flag mask of digit bytes at offset `off`. -/
def ngFastMask (pbytes : Nat → UInt8) (off : Nat) : Nat :=
  ngSumMask (fun j => ngLaneDigit pbytes off j) 16

/-- The trailing digit run of the 16-lane fast probe. -/
def ngFastRun (pbytes : Nat → UInt8) (off : Nat) : Nat :=
  if ngFastMask pbytes off = 0xFFFF then 16
  else ctzNatAux (0xFFFF - ngFastMask pbytes off) 16

/-- The number of leading digit bytes in a 16-lane mask. -/
def ngGeMask (pbytes : Nat → UInt8) (off : Nat) : Nat :=
  ngSumMask (fun j => decide (0x30 ≤ (pbytes (off + j)).toNat)) 16

/-- The number of bytes in a 16-lane mask at most `'9'`. -/
def ngLeMask (pbytes : Nat → UInt8) (off : Nat) : Nat :=
  ngSumMask (fun j => decide ((pbytes (off + j)).toNat ≤ 0x39)) 16

/-- Whether the digit check at index `i` rejects the lexeme. -/
def ngFail (pbytes : Nat → UInt8) (n : Nat) (i : Nat) : Bool :=
  decide (n ≤ i) || !ngIsDigit (pbytes i)

/-- The digit scan loop with `k` remaining iterations. -/
def ngDigitScanAux (pbytes : Nat → UInt8) (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | k + 1, i =>
      if decide (i < n) && ngIsDigit (pbytes i) then
        ngDigitScanAux pbytes n k (i + 1)
      else i

/-- The digit scan loop from index `i`. -/
def ngDigitScan (pbytes : Nat → UInt8) (n : Nat) (i : Nat) : Nat :=
  ngDigitScanAux pbytes n (n - i) i

/-- The final end-of-number check. -/
def ngFinal (pbytes : Nat → UInt8) (n : Nat) (i : Nat) : Bool × Option Nat :=
  if i ≠ n then (false, some i) else (true, none)

/-- The index after an exponent marker. -/
def ngExpI1 (i : Nat) : Nat := i + 1

/-- The index after an optional exponent sign. -/
def ngExpI2 (pbytes : Nat → UInt8) (n : Nat) (i : Nat) : Nat :=
  let i1 := ngExpI1 i
  if decide (i1 < n) && ngIsSign (pbytes i1) then i1 + 1 else i1

/-- The exponent part and final check from index `i`. -/
def ngExponent (pbytes : Nat → UInt8) (n : Nat) (i : Nat) : Bool × Option Nat :=
  if decide (i < n) && ngIsExp (pbytes i) then
    let i2 := ngExpI2 pbytes n i
    if ngFail pbytes n i2 then
      (false, some i2)
    else
      ngFinal pbytes n (ngDigitScan pbytes n i2)
  else
    ngFinal pbytes n i

/-- The fraction part, exponent part, and final check from index `i`. -/
def ngAfterInt (pbytes : Nat → UInt8) (n : Nat) (i : Nat) : Bool × Option Nat :=
  if decide (i < n) && ngIsDot (pbytes i) then
    let i1 := i + 1
    if ngFail pbytes n i1 then
      (false, some i1)
    else
      ngExponent pbytes n (ngDigitScan pbytes n i1)
  else
    ngExponent pbytes n i

/-- The integer-part branches after the optional leading sign. -/
def ngInteger (pbytes : Nat → UInt8) (n : Nat) (i : Nat) : Bool × Option Nat :=
  if ngIsZero (pbytes i) then ngAfterInt pbytes n (i + 1)
  else if ngIsNonzeroDigit (pbytes i) then
    ngAfterInt pbytes n (ngDigitScan pbytes n i)
  else (false, some i)

/-- The scalar grammar from a given index after the optional leading sign. -/
def ngAfterSign (pbytes : Nat → UInt8) (n : Nat) (i : Nat) :
    Bool × Option Nat :=
  if decide (n ≤ i) then (false, some i) else ngInteger pbytes n i

/-- The scalar decimal grammar from the start. -/
def ngScalar (pbytes : Nat → UInt8) (n : Nat) : Bool × Option Nat :=
  let i0 := if decide (0 < n) && ngIsMinus (pbytes 0) then 1 else 0
  ngAfterSign pbytes n i0

/-- The 16-lane fast-path acceptance test. -/
def ngFastCond (pbytes : Nat → UInt8) (n : Nat) : Bool :=
  let i0 := if decide (0 < n) && ngIsMinus (pbytes 0) then 1 else 0
  ((decide (i0 < n) && ngIsZero (pbytes i0)) && decide (i0 + 1 = n)) ||
    ((decide (i0 < n) && ngIsNonzeroDigit (pbytes i0)) &&
      decide (i0 + ngFastRun pbytes i0 = n))

/-! ## The source-level model -/

/-- The source-level result of `numGrammar`: whether the lexeme is accepted and,
on rejection, the offending index written to `errp`. -/
def numGrammarModel (pbytes : Nat → UInt8) (n : Nat) : Bool × Option Nat :=
  if ngFastCond pbytes n then (true, none) else ngScalar pbytes n

/-! ## Concrete starting state -/

/-- The initialized `n + 16` byte buffer at allocation 0. -/
def numGrammarBufAlloc (pbytes : Nat → UInt8) (n : Nat) : Alloc :=
  { extent := n + 16
    bytes := fun j => if j < n + 16 then pbytes j else 0
    init := fun j => decide (j < n + 16) }

/-- The `[*]const u8` argument descriptor. -/
def numGrammarPtr : PtrDesc :=
  { alloc := 0, offset := 0, elem := .u8, isConst := true, many := true }

/-- The pointer descriptor after adding byte offset `off`. -/
def numGrammarPtrAt (off : Nat) : PtrDesc :=
  { alloc := 0, offset := off, elem := .u8, isConst := true, many := true }

/-- The single-item pointer descriptor after casting to `*align(1) const
@Vector(16, u8)`. -/
def numGrammarVecPtr (off : Nat) : PtrDesc :=
  { alloc := 0, offset := off, elem := .u8, isConst := true, many := false }

/-- The single-item `*u64` descriptor for `errp`. -/
def numGrammarErrpPtr : PtrDesc :=
  { alloc := 1, offset := 0, elem := .u64, isConst := false, many := false }

/-- The starting heap holding the document buffer and the empty errp target. -/
def numGrammarStartHeap (pbytes : Nat → UInt8) (n : Nat) : Heap :=
  (Heap.empty.setAlloc 0 (numGrammarBufAlloc pbytes n)).setAlloc 1
    (Alloc.empty 8)

/-- The heap after writing `w` little-endian into the errp target. -/
def numGrammarErrpHeapWith (pbytes : Nat → UInt8) (n : Nat) (w : Nat) : Heap :=
  Ptr.storeLoop (numGrammarStartHeap pbytes n) 1 0 w 8 0

/-- The starting state for the denotation theorem. -/
def numGrammarStartState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { initialState with heap := numGrammarStartHeap pbytes n }

/-- The `p` argument value. -/
def numGrammarPVal (pbytes : Nat → UInt8) (n : Nat) : Val :=
  .manyPtr numGrammarPtr Ty.u8

/-- The `n` argument value. -/
def numGrammarNVal (n : Nat) : Val := .scalar (.int false 64 n)

/-- The `errp` argument value. -/
def numGrammarErrpVal : Val := .singlePtr numGrammarErrpPtr Ty.u64

/-- The call fuel. -/
def numGrammarFuel (n : Nat) : Nat := 1000 + n

/-- The constant `p` value used in the parameter environment. -/
private def ngPVal : Val := .manyPtr numGrammarPtr Ty.u8

/-! ## Mask and digit-scan arithmetic -/

private theorem sum_range_le_mask (f : Nat → Nat) : ∀ n,
    (∀ i < n, f i ≤ 2 ^ i) →
      ((List.range n).map f).sum ≤ 2 ^ n - 1 := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ k ih =>
      intro hf
      rw [List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      have hk := ih (fun i hi => hf i (by omega))
      have hkk : f k ≤ 2 ^ k := hf k (by omega)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      have hsub : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
        rw [hpow]
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      rw [hsub]
      omega

private theorem ngSumMask_lt (f : Nat → Bool) (k : Nat) :
    ngSumMask f k < 2 ^ k := by
  unfold ngSumMask
  have hle := sum_range_le_mask (fun j => if f j then 2 ^ j else 0) k
    (by
      intro i _
      by_cases h : f i <;> simp [h])
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

private theorem ngSumMask_testBit (f : Nat → Bool) :
    ∀ k j, j < k → (ngSumMask f k).testBit j = f j := by
  intro k
  induction k with
  | zero =>
      intro j hj
      omega
  | succ k ih =>
      intro j hj
      have hklt := ngSumMask_lt f k
      have hstep : ngSumMask f (k + 1) =
          ngSumMask f k + (if f k then 2 ^ k else 0) := by
        unfold ngSumMask
        rw [List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton]
      rw [hstep]
      by_cases hf : f k
      · rw [if_pos hf]
        by_cases hjk : j < k
        · rw [Nat.add_comm (ngSumMask f k) (2 ^ k)]
          rw [Nat.testBit_two_pow_add_gt hjk (ngSumMask f k)]
          exact ih j hjk
        · have hjk' : j = k := by omega
          rw [hjk']
          rw [Nat.add_comm (ngSumMask f k) (2 ^ k)]
          rw [Nat.testBit_two_pow_add_eq]
          have hfalse : (ngSumMask f k).testBit k = false :=
            Nat.testBit_lt_two_pow hklt
          simp [hfalse, hf]
      · rw [if_neg hf, Nat.add_zero]
        by_cases hjk : j < k
        · exact ih j hjk
        · have hjk' : j = k := by omega
          rw [hjk']
          have hfalse : (ngSumMask f k).testBit k = false :=
            Nat.testBit_lt_two_pow hklt
          simp [hfalse, hf]

private theorem ngSumMask_and (f g : Nat → Bool) (k : Nat) :
    ngSumMask f k &&& ngSumMask g k = ngSumMask (fun j => f j && g j) k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · simp [ngSumMask_testBit f k i hi, ngSumMask_testBit g k i hi,
      ngSumMask_testBit (fun j => f j && g j) k i hi]
  · have hle : k ≤ i := by omega
    have hpow : 2 ^ k ≤ 2 ^ i :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hfi : (ngSumMask f k).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ngSumMask_lt f k) hpow)
    have hgi : (ngSumMask g k).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ngSumMask_lt g k) hpow)
    have hhi : (ngSumMask (fun j => f j && g j) k).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (ngSumMask_lt (fun j => f j && g j) k) hpow)
    rw [hfi, hgi, hhi]
    simp

private theorem ngIsDigit_decide (b : UInt8) :
    ngIsDigit b =
      (decide (0x30 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) := by
  unfold ngIsDigit
  by_cases h1 : 0x30 ≤ b.toNat <;>
    by_cases h2 : b.toNat ≤ 0x39 <;> simp [h1, h2]

private theorem ctzNatAux_lt_of_pos (n k : Nat) (hpos : 0 < n) (hlt : n < 2 ^ k) :
    ctzNatAux n k < k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      by_cases hodd : n % 2 = 1
      · simp [ctzNatAux, hodd]
      · have hn2pos : 0 < n / 2 := by
          have hmod := Nat.mod_two_eq_zero_or_one n
          have hdec := Nat.div_add_mod n 2
          rcases hmod with h0 | h1
          · omega
          · exact absurd h1 hodd
        have hn2lt : n / 2 < 2 ^ k := by
          have hdec := Nat.div_add_mod n 2
          have hmod := Nat.mod_two_eq_zero_or_one n
          rcases hmod with h0 | h1
          · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
              rw [Nat.pow_succ]
              omega
            rw [hpow] at hlt
            omega
          · exact absurd h1 hodd
        have hih := ih (n / 2) hn2pos hn2lt
        simp only [ctzNatAux, if_neg hodd]
        omega

private theorem ngFastMask_eq_and (pbytes : Nat → UInt8) (off : Nat) :
    ngFastMask pbytes off = ngGeMask pbytes off &&& ngLeMask pbytes off := by
  unfold ngFastMask ngGeMask ngLeMask
  have hfun : (fun j => ngLaneDigit pbytes off j) =
      (fun j => decide (0x30 ≤ (pbytes (off + j)).toNat) &&
        decide ((pbytes (off + j)).toNat ≤ 0x39)) := by
    funext j
    unfold ngLaneDigit
    exact ngIsDigit_decide (pbytes (off + j))
  rw [hfun]
  exact (ngSumMask_and
    (fun j => decide (0x30 ≤ (pbytes (off + j)).toNat))
    (fun j => decide ((pbytes (off + j)).toNat ≤ 0x39)) 16).symm

private theorem ngFastMask_lt (pbytes : Nat → UInt8) (off : Nat) :
    ngFastMask pbytes off < 2 ^ 16 := by
  exact ngSumMask_lt _ 16

private theorem ngGeMask_lt (pbytes : Nat → UInt8) (off : Nat) :
    ngGeMask pbytes off < 2 ^ 16 := by
  exact ngSumMask_lt _ 16

private theorem ngLeMask_lt (pbytes : Nat → UInt8) (off : Nat) :
    ngLeMask pbytes off < 2 ^ 16 := by
  exact ngSumMask_lt _ 16

private theorem ngFastRun_le (pbytes : Nat → UInt8) (off : Nat) :
    ngFastRun pbytes off ≤ 16 := by
  unfold ngFastRun
  split
  · omega
  · exact ctzNatAux_le _ 16

private theorem ngFastRun_eq_sixteen_iff (pbytes : Nat → UInt8) (off : Nat) :
    ngFastRun pbytes off = 16 ↔ ngFastMask pbytes off = 0xFFFF := by
  unfold ngFastRun
  split <;> rename_i h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · have hsub : 0xFFFF - ngFastMask pbytes off ≠ 0 := by
      have hlt := ngFastMask_lt pbytes off
      omega
    have hsublt : 0xFFFF - ngFastMask pbytes off < 2 ^ 16 := by
      have hlt := ngFastMask_lt pbytes off
      omega
    have hltf := ctzNatAux_lt_of_pos (0xFFFF - ngFastMask pbytes off) 16
      (by omega) hsublt
    constructor
    · intro h16
      omega
    · intro h15
      exact absurd h15 h

private theorem ngMask_sub_lt (pbytes : Nat → UInt8) (off : Nat) :
    0xFFFF - ngFastMask pbytes off < 2 ^ 16 := by
  have hlt := ngFastMask_lt pbytes off
  omega

private theorem ngMask_sub_ne_zero_of_ne (pbytes : Nat → UInt8) (off : Nat)
    (h : ngFastMask pbytes off ≠ 0xFFFF) :
    0xFFFF - ngFastMask pbytes off ≠ 0 := by
  have hlt := ngFastMask_lt pbytes off
  omega

private theorem nat_and_ffff_eq_self (x : Nat) (hx : x < 2 ^ 16) :
    x &&& 0xFFFF = x := by
  have hffff : (0xFFFF : Nat) = 2 ^ 16 - 1 := by decide
  rw [hffff]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hx

/-! ## Heap and pointer facts -/

private theorem ngStartHeap_lookup0 (pbytes : Nat → UInt8) (n : Nat) :
    (numGrammarStartHeap pbytes n).lookup 0 =
      some (numGrammarBufAlloc pbytes n) := by
  simp [numGrammarStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem ngStartHeap_lookup1 (pbytes : Nat → UInt8) (n : Nat) :
    (numGrammarStartHeap pbytes n).lookup 1 = some (Alloc.empty 8) := by
  simp [numGrammarStartHeap, Heap.setAlloc, Heap.lookup, Heap.empty]

private theorem ngReadBytePtr (pbytes : Nat → UInt8) (n k : Nat)
    (hk : k < n + 16) :
    Ptr.read? numGrammarPtr (numGrammarStartHeap pbytes n) k =
      .ok (pbytes k).toNat := by
  have hlook := ngStartHeap_lookup0 pbytes n
  have hun : Ptr.uninit? (numGrammarBufAlloc pbytes n) k 1 = none := by
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, numGrammarBufAlloc, hk]
  have hfault : Ptr.readFault? numGrammarPtr (numGrammarStartHeap pbytes n) k =
      none := by
    unfold Ptr.readFault?
    simp only [numGrammarPtr, hlook, Core.Ty.bytes_u8, Nat.mul_one,
      Nat.zero_add]
    have hb : decide (k + 1 ≤ (numGrammarBufAlloc pbytes n).extent) = true := by
      have hle : k + 1 ≤ n + 16 := by omega
      simp [numGrammarBufAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (numGrammarBufAlloc pbytes n) k 1 =
      (pbytes k).toNat := by
    have hk16 : k < n + 16 := hk
    simp [Ptr.bytesNat, numGrammarBufAlloc, hk16]
  have hread : Ptr.read? numGrammarPtr (numGrammarStartHeap pbytes n) k =
      .ok (pbytes k).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, numGrammarPtr, hbytes, Nat.mul_one, Nat.zero_add]
  exact hread

private theorem ngReadByteVecPtr (pbytes : Nat → UInt8) (n off k : Nat)
    (hk : off + k < n + 16) :
    Ptr.read? (numGrammarVecPtr off) (numGrammarStartHeap pbytes n) k =
      .ok (pbytes (off + k)).toNat := by
  have hlook := ngStartHeap_lookup0 pbytes n
  have hun : Ptr.uninit? (numGrammarBufAlloc pbytes n) (off + k) 1 = none := by
    simp [Ptr.uninit?, Alloc.readable, Alloc.inBounds, numGrammarBufAlloc, hk]
  have hfault : Ptr.readFault? (numGrammarVecPtr off)
      (numGrammarStartHeap pbytes n) k = none := by
    unfold Ptr.readFault?
    simp only [numGrammarVecPtr, hlook, Core.Ty.bytes_u8, Nat.mul_one]
    have hb : decide (off + k + 1 ≤ (numGrammarBufAlloc pbytes n).extent) = true := by
      have hle : off + k + 1 ≤ n + 16 := by omega
      simp [numGrammarBufAlloc, hle]
    rw [if_pos hb]
    exact hun
  have hbytes : Ptr.bytesNat (numGrammarBufAlloc pbytes n) (off + k) 1 =
      (pbytes (off + k)).toNat := by
    have hk16 : off + k < n + 16 := hk
    simp [Ptr.bytesNat, numGrammarBufAlloc, hk16]
  have hread : Ptr.read? (numGrammarVecPtr off) (numGrammarStartHeap pbytes n) k =
      .ok (pbytes (off + k)).toNat := by
    unfold Ptr.read?
    rw [hfault]
    simp [hlook, numGrammarVecPtr, hbytes]
  exact hread

private theorem ngReadValByte (pbytes : Nat → UInt8) (n k : Nat)
    (hk : k < n + 16) :
    PtrOps.readVal? numGrammarPtr Ty.u8 (numGrammarStartHeap pbytes n) k =
      .ok (.scalar (.int false 8 (pbytes k).toNat)) := by
  have hptrBytes : numGrammarPtr.elem.bytes = 1 := rfl
  have hsize : Ty.u8.byteSize? = some 1 := rfl
  have hread := ngReadBytePtr pbytes n k hk
  have hval : Val.ofIntAt? Ty.u8 (pbytes k).toNat =
      some (.scalar (.int false 8 (pbytes k).toNat)) := by
    have hlt := (pbytes k).toNat_lt
    simp [Val.ofIntAt?, SVal.ofIntAt?, hlt]
  simp [PtrOps.readVal?, hsize, hptrBytes, hread, hval]

private def ngLanes (pbytes : Nat → UInt8) (off : Nat) : List Val :=
  (List.range 16).map fun j => .scalar (.int false 8 (pbytes (off + j)).toNat)

private theorem ngReadVecU8Aux_spec (pbytes : Nat → UInt8) (n off lanes : Nat)
    (hbound : off + lanes ≤ n + 16) :
    ∀ k, k ≤ lanes →
      PtrOps.readVecU8Aux (numGrammarVecPtr off)
          (numGrammarStartHeap pbytes n) lanes k =
        .ok ((List.range (lanes - k)).map fun j =>
          .scalar (.int false 8 (pbytes (off + k + j)).toNat)) := by
  have key : ∀ d k, d = lanes - k → k ≤ lanes →
      PtrOps.readVecU8Aux (numGrammarVecPtr off)
          (numGrammarStartHeap pbytes n) lanes k =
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
        rw [ngReadByteVecPtr pbytes n off k (by omega)]
        simp only [Except.ok.injEq]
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
  intro k hk
  exact key (lanes - k) k rfl hk

private theorem ngReadVec (pbytes : Nat → UInt8) (n off : Nat)
    (hbound : off + 16 ≤ n + 16) :
    PtrOps.readVec? (numGrammarVecPtr off) 16 Ty.u8
        (numGrammarStartHeap pbytes n) =
      .ok (.vector Ty.u8 (ngLanes pbytes off)) := by
  simp only [PtrOps.readVec?]
  have hbp : ({ numGrammarVecPtr off with elem := Zjson.Core.Ty.u8 } : PtrDesc) =
      numGrammarVecPtr off := rfl
  rw [hbp, ngReadVecU8Aux_spec pbytes n off 16 hbound 0 (by omega)]
  simp [ngLanes]

private theorem ngErrp_write (pbytes : Nat → UInt8) (n w : Nat)
    (hw : w < 2 ^ 64) :
    PtrOps.writeVal? numGrammarErrpPtr Ty.u64 (numGrammarStartHeap pbytes n) 0
        (.scalar (.int false 64 w)) =
      .ok (numGrammarErrpHeapWith pbytes n w) := by
  have hlook := ngStartHeap_lookup1 pbytes n
  have hptrBytes : numGrammarErrpPtr.elem.bytes = 8 := rfl
  have hsize : Ty.u64.byteSize? = some 8 := rfl
  have hmax : Ty.u64.maxValue? = some (2 ^ 64 - 1) := by
    simp [Ty.maxValue?]
  have hle : w ≤ 2 ^ 64 - 1 := by omega
  have hext : (Alloc.empty 8).extent = 8 := rfl
  have hfault : Ptr.writeFault? numGrammarErrpPtr
      (numGrammarStartHeap pbytes n) 0 = none := by
    simp [Ptr.writeFault?, numGrammarErrpPtr, hlook, hext, Alloc.empty]
  have hwrite : Ptr.write? numGrammarErrpPtr (numGrammarStartHeap pbytes n) 0 w =
      .ok (numGrammarErrpHeapWith pbytes n w) := by
    unfold Ptr.write?
    rw [hfault]
    simp [numGrammarErrpHeapWith, numGrammarErrpPtr]
  simp [PtrOps.writeVal?, Val.asNat?, hsize, hptrBytes, hmax, hle, hwrite]

/-! ## Pure expression evaluation -/

private def ngExprDepth : Expr → Nat
  | .binop _ _ _ a b => 1 + max (ngExprDepth a) (ngExprDepth b)
  | .cast _ _ _ a => 1 + ngExprDepth a
  | .index _ _ a b => 1 + max (ngExprDepth a) (ngExprDepth b)
  | .deref _ _ a => 1 + ngExprDepth a
  | .unop _ _ _ a => 1 + ngExprDepth a
  | .builtin _ _ _ args =>
      2 + args.foldr (fun a acc => max (ngExprDepth a) acc) 0
  | .ifE _ _ c t e =>
      1 + max (ngExprDepth c) (max (ngExprDepth t) (ngExprDepth e))
  | _ => 1

private theorem val_asBool_eq_true (v : Val) (h : v.asBool? = some true) :
    v = .scalar (.bool true) := by
  cases v with
  | scalar sv =>
      cases sv with
      | bool b =>
          simp [Val.asBool?] at h
          rw [h]
      | unit => simp [Val.asBool?] at h
      | int _ _ _ => simp [Val.asBool?] at h
      | f64 _ => simp [Val.asBool?] at h
  | slice _ _ => simp [Val.asBool?] at h
  | manyPtr _ _ => simp [Val.asBool?] at h
  | singlePtr _ _ => simp [Val.asBool?] at h
  | opt _ _ => simp [Val.asBool?] at h
  | array _ _ => simp [Val.asBool?] at h
  | vector _ _ => simp [Val.asBool?] at h
  | err _ _ => simp [Val.asBool?] at h
  | ok _ _ => simp [Val.asBool?] at h
  | enum _ _ _ => simp [Val.asBool?] at h
  | strct _ _ => simp [Val.asBool?] at h
  | fnPtr _ _ => simp [Val.asBool?] at h

private theorem val_asBool_eq_false (v : Val) (h : v.asBool? = some false) :
    v = .scalar (.bool false) := by
  cases v with
  | scalar sv =>
      cases sv with
      | bool b =>
          simp [Val.asBool?] at h
          rw [h]
      | unit => simp [Val.asBool?] at h
      | int _ _ _ => simp [Val.asBool?] at h
      | f64 _ => simp [Val.asBool?] at h
  | slice _ _ => simp [Val.asBool?] at h
  | manyPtr _ _ => simp [Val.asBool?] at h
  | singlePtr _ _ => simp [Val.asBool?] at h
  | opt _ _ => simp [Val.asBool?] at h
  | array _ _ => simp [Val.asBool?] at h
  | vector _ _ => simp [Val.asBool?] at h
  | err _ _ => simp [Val.asBool?] at h
  | ok _ _ => simp [Val.asBool?] at h
  | enum _ _ _ => simp [Val.asBool?] at h
  | strct _ _ => simp [Val.asBool?] at h
  | fnPtr _ _ => simp [Val.asBool?] at h

private def evalNGExpr (p : Program) (st : State) :
    Expr → Option (Val × State)
  | .unitLit _ => some (.scalar .unit, st)
  | .boolLit _ b => some (.scalar (.bool b), st)
  | .intLit _ t n => (Val.ofIntAt? t n).map (fun v => (v, st))
  | .local _ x _ =>
      match Env.lookup st.env x with
      | some b => some (b.val, st)
      | none => none
  | .binop _ _ op a b =>
      match evalNGExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalNGExpr p st1 b with
          | none => none
          | some (vb, st2) =>
              match evalBin op va vb with
              | .ok v => some (v, st2)
              | .error _ => none
  | .cast _ k t a =>
      match evalNGExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalCast k t va with
          | .ok v => some (v, st1)
          | .error _ => none
  | .index _ _ base idx =>
      match evalNGExpr p st base with
      | none => none
      | some (vb, st1) =>
          match evalNGExpr p st1 idx with
          | none => none
          | some (vi, st2) =>
              match evalIndex st2.heap vb vi with
              | .ok v => some (v, st2)
              | .error _ => none
  | .deref _ _ a =>
      match evalNGExpr p st a with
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
  | .unop _ _ op a =>
      match evalNGExpr p st a with
      | none => none
      | some (va, st1) =>
          match evalUn op va with
          | .ok v => some (v, st1)
          | .error _ => none
  | .builtin _ ty b args =>
      match b, args with
      | .splat, [a] =>
          match evalNGExpr p st a with
          | none => none
          | some (va, st1) =>
              match ty with
              | .vector n elem =>
                  if va.hasTy elem then
                    some (.vector elem (List.replicate n va), st1)
                  else none
              | _ => none
      | .ctz, [a] =>
          match evalNGExpr p st a with
          | none => none
          | some (va, st1) =>
              match ty, va.ty?, va.asNat? with
              | .int false w, some (.int false w'), some n =>
                  if (w == w') && decide (0 < w ∧ w ≤ 64) then
                    if n = 0 then none
                    else if n < 2 ^ w then
                      match Val.ofIntAt? (.int false w) (ctzNatAux n w) with
                      | some v => some (v, st1)
                      | none => none
                    else none
                  else none
              | _, _, _ => none
      | _, _ => none
  | .ifE _ _ cond thenE elseE =>
      match evalNGExpr p st cond with
      | none => none
      | some (vc, st1) =>
          match vc.asBool? with
          | some true => evalNGExpr p st1 thenE
          | some false => evalNGExpr p st1 elseE
          | none => none
  | _ => none

private def evalNGExpr_state_aux (p : Program) (e : Expr) :
    ∀ (st : State) (v : Val) (st' : State),
      evalNGExpr p st e = some (v, st') → st' = st :=
  match e with
  | .unitLit _ => by
      intro st v st' h
      simp only [evalNGExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .boolLit _ _ => by
      intro st v st' h
      simp only [evalNGExpr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | .intLit _ t n => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases hv : Val.ofIntAt? t n with
      | none => simp [hv] at h
      | some x =>
          simp only [hv, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .local _ x _ => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases hl : Env.lookup st.env x with
      | none => simp [hl] at h
      | some b =>
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          rfl
  | .binop _ _ op a b => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases ha : evalNGExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hb : evalNGExpr p st1 b with
          | none => simp [hb] at h
          | some rb =>
              obtain ⟨vb, st2⟩ := rb
              simp only [hb] at h
              cases ho : evalBin op va vb with
              | error f => simp [ho] at h
              | ok v0 =>
                  simp only [ho, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalNGExpr_state_aux p b st1 vb st2 hb).trans
                    (evalNGExpr_state_aux p a st va st1 ha)
  | .cast _ k t a => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases ha : evalNGExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hc : evalCast k t va with
          | error f => simp [hc] at h
          | ok v0 =>
              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact evalNGExpr_state_aux p a st va st1 ha
  | .index _ _ base idx => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases hbase : evalNGExpr p st base with
      | none => simp [hbase] at h
      | some rb =>
          obtain ⟨vb, st1⟩ := rb
          simp only [hbase] at h
          cases hidx : evalNGExpr p st1 idx with
          | none => simp [hidx] at h
          | some ri =>
              obtain ⟨vi, st2⟩ := ri
              simp only [hidx] at h
              cases hev : evalIndex st2.heap vb vi with
              | error f => simp [hev] at h
              | ok v0 =>
                  simp only [hev, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact (evalNGExpr_state_aux p idx st1 vi st2 hidx).trans
                    (evalNGExpr_state_aux p base st vb st1 hbase)
  | .deref _ _ a => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases ha : evalNGExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases va with
          | singlePtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalNGExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalNGExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalNGExpr_state_aux p a st (.singlePtr d elem) st1 ha
          | manyPtr d elem =>
              cases hr : PtrOps.readElem? d elem st1.heap with
              | error f => simp [evalNGExpr, ha, hr] at h
              | ok v0 =>
                  simp only [evalNGExpr, ha, hr, Option.some.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨_, rfl⟩ := h
                  exact evalNGExpr_state_aux p a st (.manyPtr d elem) st1 ha
          | _ => simp [evalNGExpr, ha] at h
  | .unop _ _ op a => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases ha : evalNGExpr p st a with
      | none => simp [ha] at h
      | some ra =>
          obtain ⟨va, st1⟩ := ra
          simp only [ha] at h
          cases hu : evalUn op va with
          | error f => simp [hu] at h
          | ok v0 =>
              simp only [hu, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h
              exact evalNGExpr_state_aux p a st va st1 ha
  | .builtin _ ty b args => by
      intro st v st' h
      cases b with
      | splat =>
          cases args with
          | nil => simp [evalNGExpr] at h
          | cons arg rest =>
              cases rest with
              | cons _ _ => simp [evalNGExpr] at h
              | nil =>
                  simp only [evalNGExpr] at h
                  cases ha : evalNGExpr p st arg with
                  | none => simp [ha] at h
                  | some ra =>
                      obtain ⟨va, st1⟩ := ra
                      simp only [ha] at h
                      cases ty with
                      | vector n elem =>
                          by_cases hty : va.hasTy elem = true
                          · simp only [evalNGExpr, ha, hty, if_true,
                              Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨_, rfl⟩ := h
                            exact evalNGExpr_state_aux p arg st va st1 ha
                          · have hty' : va.hasTy elem = false := by
                              cases hh : va.hasTy elem <;> simp_all
                            simp [evalNGExpr, ha, hty'] at h
                      | _ => simp [evalNGExpr, ha] at h
      | ctz =>
          cases args with
          | nil => simp [evalNGExpr] at h
          | cons arg rest =>
              cases rest with
              | cons _ _ => simp [evalNGExpr] at h
              | nil =>
                  simp only [evalNGExpr] at h
                  cases ha : evalNGExpr p st arg with
                  | none => simp [ha] at h
                  | some ra =>
                      obtain ⟨va, st1⟩ := ra
                      simp only [ha] at h
                      cases ty with
                      | int s w =>
                          cases s with
                          | true => simp [evalNGExpr, ha] at h
                          | false =>
                              cases hvty : va.ty? with
                              | none => simp [evalNGExpr, ha, hvty] at h
                              | some vt =>
                                  cases vt with
                                  | int s' w' =>
                                      cases s' with
                                      | true => simp [evalNGExpr, ha, hvty] at h
                                      | false =>
                                          cases hnat : va.asNat? with
                                          | none => simp [evalNGExpr, ha, hvty, hnat] at h
                                          | some n =>
                                              simp only [evalNGExpr, ha, hvty, hnat] at h
                                              split at h
                                              · split at h
                                                · simp at h
                                                · split at h
                                                  · cases hof : Val.ofIntAt? (.int false w)
                                                        (ctzNatAux n w) with
                                                    | none => simp [hof] at h
                                                    | some v0 =>
                                                        simp only [hof,
                                                          Option.some.injEq,
                                                          Prod.mk.injEq] at h
                                                        obtain ⟨_, rfl⟩ := h
                                                        exact evalNGExpr_state_aux p arg
                                                          st va st1 ha
                                                  · simp at h
                                              · simp at h
                                  | _ => simp [evalNGExpr, ha, hvty] at h
                      | _ => simp [evalNGExpr, ha] at h
      | _ => simp [evalNGExpr] at h
  | .ifE _ _ cond thenE elseE => by
      intro st v st' h
      simp only [evalNGExpr] at h
      cases hc : evalNGExpr p st cond with
      | none => simp [hc] at h
      | some rc =>
          obtain ⟨vc, st1⟩ := rc
          simp only [hc] at h
          cases hb : vc.asBool? with
          | none => simp [hb] at h
          | some bv =>
              cases bv with
              | true =>
                  simp only [hb] at h
                  cases ht : evalNGExpr p st1 thenE with
                  | none => simp [ht] at h
                  | some rt =>
                      obtain ⟨vt, st2⟩ := rt
                      simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨_, rfl⟩ := h
                      exact (evalNGExpr_state_aux p thenE st1 vt st2 ht).trans
                        (evalNGExpr_state_aux p cond st vc st1 hc)
              | false =>
                  simp only [hb] at h
                  cases hf : evalNGExpr p st1 elseE with
                  | none => simp [hf] at h
                  | some rf =>
                      obtain ⟨vf, st2⟩ := rf
                      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨_, rfl⟩ := h
                      exact (evalNGExpr_state_aux p elseE st1 vf st2 hf).trans
                        (evalNGExpr_state_aux p cond st vc st1 hc)
  | .f64Lit _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .strLit _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .errLit _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .nullLit _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .undefinedLit _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .len _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .subslice _ _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .field _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .unwrapOpt _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .orelseE _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .catchE _ _ _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .tryE _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .switchE _ _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .call _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .callExtern _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .callIndirect _ _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .typeRef _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .structLit _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .arrayLit _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .addrOf _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .comptimeConst _ _ _ => by intro st v st' h; simp [evalNGExpr] at h
  | .tableConst _ _ _ => by intro st v st' h; simp [evalNGExpr] at h

private theorem evalNGExpr_state (p : Program) (st st' : State) (e : Expr) (v : Val)
    (h : evalNGExpr p st e = some (v, st')) : st' = st :=
  evalNGExpr_state_aux p e st v st' h

private theorem runTask_expr_eval (p : Program) (o : ExternOracle) :
    ∀ (fuel : Nat) (e : Expr) (st : State) (v : Val) (st' : State),
      ngExprDepth e ≤ fuel →
      evalNGExpr p st e = some (v, st') →
      runTask p o fuel (.expr st e) = .ev (.ok v st') := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind F ih =>
      intro e st v st' hd he
      cases F with
      | zero =>
          have hpos : 0 < ngExprDepth e := by
            cases e <;> simp [ngExprDepth] <;> omega
          omega
      | succ K =>
          cases e with
          | unitLit s =>
              simp only [evalNGExpr, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
          | boolLit s b =>
              simp only [evalNGExpr, Option.some.injEq, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              rw [runTask.eq_def]
          | intLit s t n =>
              simp only [evalNGExpr] at he
              cases hv : Val.ofIntAt? t n with
              | none => simp [hv] at he
              | some x =>
                  simp only [hv, Option.map_some, Option.some.injEq,
                    Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  rw [runTask.eq_def]
                  simp [hv]
          | «local» s x t =>
              simp only [evalNGExpr] at he
              cases hl : Env.lookup st.env x with
              | none => simp [hl] at he
              | some b =>
                  simp only [hl, Option.some.injEq, Prod.mk.injEq] at he
                  obtain ⟨rfl, rfl⟩ := he
                  rw [runTask.eq_def]
                  simp [hl]
          | binop s ty op a b =>
              simp only [ngExprDepth] at hd
              have hmax : max (ngExprDepth a) (ngExprDepth b) ≤ K := by omega
              have hda : ngExprDepth a ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdb : ngExprDepth b ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalNGExpr] at he
              cases ha : evalNGExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases hb : evalNGExpr p st1 b with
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
                          have hst1 : st1 = st := evalNGExpr_state p st st1 a va ha
                          have hst2 : st2 = st1 := evalNGExpr_state p st1 st2 b vb hb
                          subst st1
                          subst st2
                          have hRa := ih K (Nat.lt_succ_self K) a st va st hda ha
                          have hRb := ih K (Nat.lt_succ_self K) b st vb st hdb hb
                          exact runTask_expr_binop p o K st s ty op a b va vb v0
                            hRa hRb ho
          | cast s k t a =>
              simp only [ngExprDepth] at hd
              have hda : ngExprDepth a ≤ K := by omega
              simp only [evalNGExpr] at he
              cases ha : evalNGExpr p st a with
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
              simp only [ngExprDepth] at hd
              have hmax : max (ngExprDepth base) (ngExprDepth idx) ≤ K := by omega
              have hdb : ngExprDepth base ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hdi : ngExprDepth idx ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              simp only [evalNGExpr] at he
              cases hb : evalNGExpr p st base with
              | none => simp [hb] at he
              | some rb =>
                  obtain ⟨vb, st1⟩ := rb
                  simp only [hb] at he
                  cases hi : evalNGExpr p st1 idx with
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
              simp only [ngExprDepth] at hd
              have hda : ngExprDepth a ≤ K := by omega
              simp only [evalNGExpr] at he
              cases ha : evalNGExpr p st a with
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
          | unop s ty op a =>
              simp only [ngExprDepth] at hd
              have hda : ngExprDepth a ≤ K := by omega
              simp only [evalNGExpr] at he
              cases ha : evalNGExpr p st a with
              | none => simp [ha] at he
              | some ra =>
                  obtain ⟨va, st1⟩ := ra
                  simp only [ha] at he
                  cases ho : evalUn op va with
                  | error f => simp [ho] at he
                  | ok v0 =>
                      simp only [ho, Option.some.injEq, Prod.mk.injEq] at he
                      obtain ⟨rfl, rfl⟩ := he
                      have hRa := ih K (Nat.lt_succ_self K) a st va st1 hda ha
                      rw [runTask.eq_def]
                      simp [evalThen, TaskRes.asEval, hRa, ho]
          | builtin s ty b args =>
              cases b with
              | splat =>
                  cases args with
                  | nil => simp [evalNGExpr] at he
                  | cons a rest =>
                      cases rest with
                      | nil =>
                          simp [evalNGExpr] at he
                          cases K with
                          | zero =>
                              simp [ngExprDepth] at hd
                              omega
                          | succ K' =>
                              have hda : ngExprDepth a ≤ K' := by
                                simp [ngExprDepth] at hd
                                omega
                              cases ha : evalNGExpr p st a with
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
                      | cons _ _ => simp [evalNGExpr] at he
              | reduceOr => simp [evalNGExpr] at he
              | ctz =>
                  cases args with
                  | nil => simp [evalNGExpr] at he
                  | cons a rest =>
                      cases rest with
                      | nil =>
                          simp only [evalNGExpr] at he
                          cases ha : evalNGExpr p st a with
                          | none => simp [ha] at he
                          | some ra =>
                              obtain ⟨va, st1⟩ := ra
                              simp only [ha] at he
                              cases ht : va.ty? with
                              | none => simp [ht] at he
                              | some vty =>
                                  cases hn : va.asNat? with
                                  | none => simp [ht, hn] at he
                                  | some nval =>
                                      cases ty with
                                      | int signed w =>
                                          cases signed with
                                          | true => simp [ht, hn] at he
                                          | false =>
                                              cases vty with
                                              | int signed' w' =>
                                                  cases signed' with
                                                  | true => simp [ht, hn] at he
                                                  | false =>
                                                      simp only [ht, hn] at he
                                                      have hda : ngExprDepth a ≤ K := by
                                                        simp [ngExprDepth] at hd
                                                        omega
                                                      have hrun := ih K
                                                        (Nat.lt_succ_self K) a st va st1
                                                        hda ha
                                                      rw [runTask.eq_def]
                                                      simp only [evalThen, TaskRes.asEval,
                                                        hrun, ht, hn]
                                                      by_cases hcond :
                                                          ((w == w') &&
                                                            decide (0 < w ∧ w ≤ 64)) = true
                                                      · rw [if_pos hcond] at he
                                                        by_cases hz : nval = 0
                                                        · simp [hz] at he
                                                        · rw [if_neg hz] at he
                                                          by_cases hlt : nval < 2 ^ w
                                                          · rw [if_pos hlt] at he
                                                            cases hof : Val.ofIntAt? (.int false w)
                                                                (ctzNatAux nval w) with
                                                            | none => simp [hof] at he
                                                            | some v0 =>
                                                                simp only [hof,
                                                                  Option.some.injEq,
                                                                  Prod.mk.injEq] at he
                                                                obtain ⟨rfl, rfl⟩ := he
                                                                have hww : w = w' := by
                                                                  have h := hcond
                                                                  simp only [Bool.and_eq_true,
                                                                    beq_iff_eq] at h
                                                                  exact h.1
                                                                have hpos : 0 < w ∧ w ≤ 64 := by
                                                                  have h := hcond
                                                                  simp only [Bool.and_eq_true,
                                                                    decide_eq_true_eq] at h
                                                                  exact h.2
                                                                rw [if_pos hcond]
                                                                rw [if_neg hz]
                                                                rw [if_pos hlt]
                                                                try simp [hof, hww, hpos]
                                                          · simp [hlt] at he
                                                      · have hcf :
                                                            ((w == w') &&
                                                              decide (0 < w ∧ w ≤ 64)) = false := by
                                                          cases hb : ((w == w') &&
                                                            decide (0 < w ∧ w ≤ 64))
                                                          · rfl
                                                          · exact absurd hb hcond
                                                        have hcfProp : ¬
                                                            (((w == w') &&
                                                              decide (0 < w ∧ w ≤ 64)) = true) := by
                                                          rw [hcf]
                                                          decide
                                                        rw [if_neg hcfProp]
                                                        have hc := he
                                                        rw [if_neg hcfProp] at hc
                                                        simp at hc
                                              | _ => simp [ht, hn] at he
                                      | _ => simp [ht, hn] at he
                      | cons _ _ => simp [evalNGExpr] at he
              | sizeOf => simp [evalNGExpr] at he
              | offsetOf => simp [evalNGExpr] at he
              | memset => simp [evalNGExpr] at he
              | memcpy => simp [evalNGExpr] at he
              | sliceToEnd => simp [evalNGExpr] at he
              | fieldSlice _ => simp [evalNGExpr] at he
              | max => simp [evalNGExpr] at he
              | min => simp [evalNGExpr] at he
              | clz => simp [evalNGExpr] at he
              | intFromBool => simp [evalNGExpr] at he
              | memOrder => simp [evalNGExpr] at he
              | atomicLoad _ => simp [evalNGExpr] at he
              | atomicStore _ => simp [evalNGExpr] at he
              | parseIntI32 => simp [evalNGExpr] at he
          | ifE s ty cond thenE elseE =>
              simp only [ngExprDepth] at hd
              have hmax : max (ngExprDepth cond)
                  (max (ngExprDepth thenE) (ngExprDepth elseE)) ≤ K := by omega
              have hdc : ngExprDepth cond ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hmax
              have hright : max (ngExprDepth thenE) (ngExprDepth elseE) ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hmax
              have hdt : ngExprDepth thenE ≤ K :=
                Nat.le_trans (Nat.le_max_left _ _) hright
              have hde : ngExprDepth elseE ≤ K :=
                Nat.le_trans (Nat.le_max_right _ _) hright
              simp only [evalNGExpr] at he
              cases hc : evalNGExpr p st cond with
              | none => simp [hc] at he
              | some rc =>
                  obtain ⟨vc, st1⟩ := rc
                  simp only [hc] at he
                  cases hb : vc.asBool? with
                  | none => simp [hb] at he
                  | some bv =>
                      cases bv with
                      | true =>
                          simp only [hb] at he
                          have hvc := val_asBool_eq_true vc hb
                          have hrac := ih K (Nat.lt_succ_self K) cond st vc st1
                            hdc hc
                          have hrb := ih K (Nat.lt_succ_self K) thenE st1 v st'
                            hdt he
                          have hcond : runTask p o K (.expr st cond) =
                              .ev (.ok (.scalar (.bool true)) st1) := by
                            rw [hvc] at hrac
                            exact hrac
                          have hif := runTask_expr_ifE_true p o K st s ty
                            cond thenE elseE st1 st' v hcond hrb
                          exact hif
                      | false =>
                          simp only [hb] at he
                          have hvc := val_asBool_eq_false vc hb
                          have hrac := ih K (Nat.lt_succ_self K) cond st vc st1
                            hdc hc
                          have hrb := ih K (Nat.lt_succ_self K) elseE st1 v st'
                            hde he
                          have hcond : runTask p o K (.expr st cond) =
                              .ev (.ok (.scalar (.bool false)) st1) := by
                            rw [hvc] at hrac
                            exact hrac
                          have hif := runTask_expr_ifE_false p o K st s ty
                            cond thenE elseE st1 st' v hcond hrb
                          exact hif
          | f64Lit s bits => simp [evalNGExpr] at he
          | strLit s str => simp [evalNGExpr] at he
          | errLit s t n => simp [evalNGExpr] at he
          | nullLit s t => simp [evalNGExpr] at he
          | undefinedLit s t => simp [evalNGExpr] at he
          | len s a => simp [evalNGExpr] at he
          | subslice s t a lo hi => simp [evalNGExpr] at he
          | field s t a name => simp [evalNGExpr] at he
          | unwrapOpt s t a => simp [evalNGExpr] at he
          | orelseE s t a d => simp [evalNGExpr] at he
          | catchE s t errs a x d => simp [evalNGExpr] at he
          | tryE s t errs a => simp [evalNGExpr] at he
          | switchE s t scrut arms dflt => simp [evalNGExpr] at he
          | call s fid t args => simp [evalNGExpr] at he
          | callExtern s fid t args => simp [evalNGExpr] at he
          | callIndirect s t callee args => simp [evalNGExpr] at he
          | typeRef s ref => simp [evalNGExpr] at he
          | structLit s t fields => simp [evalNGExpr] at he
          | arrayLit s t elems => simp [evalNGExpr] at he
          | addrOf s t a => simp [evalNGExpr] at he
          | comptimeConst s t name => simp [evalNGExpr] at he
          | tableConst s t name => simp [evalNGExpr] at he

private theorem runTask_expr_eval' (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (e : Expr) (v : Val) (st' : State)
    (hf : ngExprDepth e ≤ fuel)
    (he : evalNGExpr p st e = some (v, st')) :
    runTask p o fuel (.expr st e) = .ev (.ok v st') :=
  runTask_expr_eval p o fuel e st v st' hf he

/-! ## Named program pieces -/

private def ngP : Expr := .local s100 0 (.manyPtr true Ty.u8)
private def ngN : Expr := .local s100 1 Ty.u64
private def ngErrp : Expr := .local s100 2 (.ptr false Ty.u64)
private def ngI : Expr := .local s100 3 Ty.u64
private def ngAtLocal : Expr := .local s100 4 (.manyPtr true Ty.u8)
private def ngVLocal : Expr := .local s100 5 (.vector 16 Ty.u8)
private def ngGeLocal : Expr := .local s100 6 Ty.u16
private def ngLeLocal : Expr := .local s100 7 Ty.u16
private def ngMLocal : Expr := .local s100 8 Ty.u16
private def ngRunLocal : Expr := .local s100 9 Ty.u64
private def ngSkip : Stmt := .skip s100
private def ngPAtI : Expr :=
  .index s100 Ty.u8 ngP (.cast s100 .intCast Ty.usize ngI)
private def ngAssignInc : Stmt :=
  .assign s100 3 (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1))
private def ngIncI : Stmt := .seq s100 ngAssignInc ngSkip
private def ngRetTrue : Stmt := .ret s100 (.boolLit s100 true)
private def ngRetFalse : Stmt := .ret s100 (.boolLit s100 false)
private def ngStoreI : Stmt :=
  .store s100 ngErrp (.intLit s100 Ty.usize 0) ngI
private def ngStoreRetFalse : Stmt := .seq s100 ngStoreI ngRetFalse
private def ngCond2 : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .gt ngN (.intLit s100 Ty.u64 0))
    (.binop s100 .bool .eq
      (.index s100 Ty.u8 ngP (.intLit s100 Ty.usize 0))
      (.intLit s100 Ty.u8 0x2D))
private def ngCond3 : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .and
      (.binop s100 .bool .lt ngI ngN)
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x30)))
    (.binop s100 .bool .eq
      (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1)) ngN)
private def ngCond4 : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .and
      (.binop s100 .bool .lt ngI ngN)
      (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x31)))
    (.binop s100 .bool .le ngPAtI (.intLit s100 Ty.u8 0x39))
private def ngAtInit : Expr :=
  .binop s100 (.manyPtr true Ty.u8) .add ngP
    (.cast s100 .ascribe Ty.usize (.cast s100 .intCast Ty.usize ngI))
private def ngVPtrTy : Ty := .ptr true (.vector 16 Ty.u8)
private def ngVInit : Expr :=
  .deref s100 (.vector 16 Ty.u8)
    (.cast s100 .ascribe ngVPtrTy
      (.cast s100 .ptrCast ngVPtrTy ngAtLocal))
private def ngSplat0 : Expr :=
  .cast s100 .ascribe (.vector 16 Ty.u8)
    (.builtin s100 (.vector 16 Ty.u8) .splat
      [.intLit s100 Ty.u8 0x30])
private def ngSplat9 : Expr :=
  .cast s100 .ascribe (.vector 16 Ty.u8)
    (.builtin s100 (.vector 16 Ty.u8) .splat
      [.intLit s100 Ty.u8 0x39])
private def ngGeInit : Expr :=
  .cast s100 .bitCast Ty.u16
    (.binop s100 (.vector 16 .bool) .ge ngVLocal ngSplat0)
private def ngLeInit : Expr :=
  .cast s100 .bitCast Ty.u16
    (.binop s100 (.vector 16 .bool) .le ngVLocal ngSplat9)
private def ngMInit : Expr :=
  .binop s100 Ty.u16 .bitAnd ngGeLocal ngLeLocal
private def ngCtzArg : Expr :=
  .binop s100 Ty.u16 .bitAnd
    (.unop s100 Ty.u16 .bitNot ngMLocal)
    (.intLit s100 Ty.u16 0xFFFF)
private def ngRunInit : Expr :=
  .ifE s100 Ty.u64
    (.binop s100 .bool .eq ngMLocal (.intLit s100 Ty.u16 0xFFFF))
    (.intLit s100 Ty.u64 16)
    (.cast s100 .ascribe Ty.u64
      (.builtin s100 Ty.u16 .ctz [ngCtzArg]))
private def ngCondInner : Expr :=
  .binop s100 .bool .eq (.binop s100 Ty.u64 .add ngI ngRunLocal) ngN
private def ngInnerIf : Stmt :=
  .seq s100 (.ite s100 ngCondInner ngRetTrue ngSkip) ngSkip
private def ngBlock4 : Stmt :=
  .decl s100 .const 4 (.manyPtr true Ty.u8) ngAtInit
    (.decl s100 .const 5 (.vector 16 Ty.u8) ngVInit
      (.decl s100 .const 6 Ty.u16 ngGeInit
        (.decl s100 .const 7 Ty.u16 ngLeInit
          (.decl s100 .const 8 Ty.u16 ngMInit
            (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)))))
private def ngCond6 : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2D))
private def ngCond7 : Expr := .binop s100 .bool .ge ngI ngN
private def ngCond8 : Expr :=
  .binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x30)
private def ngCondB : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x31))
    (.binop s100 .bool .le ngPAtI (.intLit s100 Ty.u8 0x39))
private def ngCondLoop : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .and
      (.binop s100 .bool .lt ngI ngN)
      (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x30)))
    (.binop s100 .bool .le ngPAtI (.intLit s100 Ty.u8 0x39))
private def ngWhileLoopStmt : Stmt :=
  .seq s100 (.while s100 ngCondLoop none ngIncI) ngSkip
private def ngInnerIfB : Stmt :=
  .seq s100 (.ite s100 ngCondB ngWhileLoopStmt ngStoreRetFalse) ngSkip
private def ngCond9 : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2E))
private def ngCondD : Expr :=
  .binop s100 .bool .or
    (.binop s100 .bool .or
      (.binop s100 .bool .ge ngI ngN)
      (.binop s100 .bool .lt ngPAtI (.intLit s100 Ty.u8 0x30)))
    (.binop s100 .bool .gt ngPAtI (.intLit s100 Ty.u8 0x39))
private def ngInnerDStmt : Stmt :=
  .seq s100 (.ite s100 ngCondD ngStoreRetFalse ngSkip) ngWhileLoopStmt
private def ngBlock9 : Stmt := .seq s100 ngAssignInc ngInnerDStmt
private def ngCond10 : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .or
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x65))
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x45)))
private def ngCondF : Expr :=
  .binop s100 .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .or
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2B))
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2D)))
private def ngBlock10 : Stmt :=
  .seq s100 ngAssignInc
    (.seq s100 (.ite s100 ngCondF ngIncI ngSkip) ngInnerDStmt)
private def ngCond11 : Expr := .binop s100 .bool .ne ngI ngN
private def ngBody11 : Stmt :=
  .seq s100 (.ite s100 ngCond11 ngStoreRetFalse ngSkip) ngRetTrue
private def ngBody10 : Stmt :=
  .seq s100 (.ite s100 ngCond10 ngBlock10 ngSkip) ngBody11
private def ngBody9 : Stmt :=
  .seq s100 (.ite s100 ngCond9 ngBlock9 ngSkip) ngBody10
private def ngBody8 : Stmt :=
  .seq s100 (.ite s100 ngCond8 ngIncI ngInnerIfB) ngBody9
private def ngBody7 : Stmt :=
  .seq s100 (.ite s100 ngCond7 ngStoreRetFalse ngSkip) ngBody8
private def ngBody6 : Stmt :=
  .seq s100 (.ite s100 ngCond6 ngIncI ngSkip) ngBody7
private def ngAssignZero : Stmt :=
  .assign s100 3 (.intLit s100 Ty.u64 0)
private def ngBody5 : Stmt := .seq s100 ngAssignZero ngBody6
private def ngBody4 : Stmt :=
  .seq s100 (.ite s100 ngCond4 ngBlock4 ngSkip) ngBody5
private def ngBody3 : Stmt :=
  .seq s100 (.ite s100 ngCond3 ngRetTrue ngSkip) ngBody4
private def ngThen2 : Stmt :=
  .seq s100 (.assign s100 3 (.intLit s100 Ty.u64 1)) ngSkip
private def ngBody2 : Stmt :=
  .seq s100 (.ite s100 ngCond2 ngThen2 ngSkip) ngBody3
private def ngBody : Stmt :=
  .decl s100 .var 3 Ty.u64 (.intLit s100 Ty.u64 0) ngBody2

private theorem ngBody_eq : numGrammarFunc.body = ngBody := rfl

/-! ## Machine unfolding helpers -/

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

private theorem runTask_stmt_store_ptr (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (s : Span) (base idx rhs : Expr)
    (d : PtrDesc) (elem : Ty) (st1 : State) (vi : Val) (st2 : State)
    (v : Val) (st3 : State) (h' : Heap)
    (hbase : runTask p o fuel (.expr st base) =
      .ev (.ok (.singlePtr d elem) st1))
    (hidx : runTask p o fuel (.expr st1 idx) = .ev (.ok vi st2))
    (hvi : vi.asNat? = some 0)
    (hrhs : runTask p o fuel (.expr st2 rhs) = .ev (.ok v st3))
    (hwrite : PtrOps.writeVal? d elem st3.heap 0 v = .ok h') :
    runTask p o (fuel + 1) (.stmt st (.store s base idx rhs)) =
      .ex (.normal { st3 with heap := h' }) := by
  rw [runTask.eq_def]
  simp [evalThenExitVal, TaskRes.asEval, hbase, hidx, hvi, hrhs, hwrite]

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

private theorem runTask_stmt_ret_hov (p : Program) (o : ExternOracle)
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
      .ex (.returned v st')) :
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

private theorem runSkip (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 1 ≤ fuel) :
    runTask p o fuel (.stmt st ngSkip) = .ex (.normal st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  exact runTask_stmt_skip p o F st s100

private theorem runRetTrue (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st ngRetTrue) =
      .ex (.returned (.scalar (.bool true)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 1 ≤ F := by omega
  have hexpr : runTask p o F (.expr st (.boolLit s100 true)) =
      .ev (.ok (.scalar (.bool true)) st) :=
    runTask_expr_eval' p o F st (.boolLit s100 true)
      (.scalar (.bool true)) st (by simp [ngExprDepth]; omega)
      (by simp [evalNGExpr])
  have hret := runTask_stmt_ret_hov p o F st s100 (.boolLit s100 true)
    (.scalar (.bool true)) st hexpr
  simpa [ngRetTrue] using hret

private theorem runRetFalse (p : Program) (o : ExternOracle)
    (fuel : Nat) (st : State) (hfuel : 2 ≤ fuel) :
    runTask p o fuel (.stmt st ngRetFalse) =
      .ex (.returned (.scalar (.bool false)) st) := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 1 ≤ F := by omega
  have hexpr : runTask p o F (.expr st (.boolLit s100 false)) =
      .ev (.ok (.scalar (.bool false)) st) :=
    runTask_expr_eval' p o F st (.boolLit s100 false)
      (.scalar (.bool false)) st (by simp [ngExprDepth]; omega)
      (by simp [evalNGExpr])
  have hret := runTask_stmt_ret_hov p o F st s100 (.boolLit s100 false)
    (.scalar (.bool false)) st hexpr
  simpa [ngRetFalse] using hret

/-! ## Expression-evaluation helpers -/

private theorem evalNG_local (p : Program) (st : State) (x : LocalId) (ty : Ty)
    (b : Binding) (h : Env.lookup st.env x = some b) :
    evalNGExpr p st (.local s100 x ty) = some (b.val, st) := by
  simp [evalNGExpr, h]

private theorem evalNG_intLit (p : Program) (st : State) (ty : Ty) (n : Nat)
    (v : Val) (hv : Val.ofIntAt? ty n = some v) :
    evalNGExpr p st (.intLit s100 ty n) = some (v, st) := by
  simp [evalNGExpr, hv]

private theorem evalNG_boolLit (p : Program) (st : State) (b : Bool) :
    evalNGExpr p st (.boolLit s100 b) = some (.scalar (.bool b), st) := by
  simp [evalNGExpr]

private theorem evalNG_cast (p : Program) (st : State) (k : CastKind)
    (ty : Ty) (a : Expr) (va v : Val) (st1 : State)
    (ha : evalNGExpr p st a = some (va, st1))
    (hc : evalCast k ty va = .ok v) :
    evalNGExpr p st (.cast s100 k ty a) = some (v, st1) := by
  simp [evalNGExpr, ha, hc]

private theorem evalNG_binop (p : Program) (st : State) (ty : Ty) (op : BinOp)
    (a b : Expr) (va vb v : Val) (st1 st2 : State)
    (ha : evalNGExpr p st a = some (va, st1))
    (hb : evalNGExpr p st1 b = some (vb, st2))
    (ho : evalBin op va vb = .ok v) :
    evalNGExpr p st (.binop s100 ty op a b) = some (v, st2) := by
  simp [evalNGExpr, ha, hb, ho]

private theorem evalNG_index (p : Program) (st : State) (ty : Ty)
    (base idx : Expr) (vb vi v : Val) (st1 st2 : State)
    (hb : evalNGExpr p st base = some (vb, st1))
    (hi : evalNGExpr p st1 idx = some (vi, st2))
    (hev : evalIndex st2.heap vb vi = .ok v) :
    evalNGExpr p st (.index s100 ty base idx) = some (v, st2) := by
  simp [evalNGExpr, hb, hi, hev]

private theorem evalNG_unop (p : Program) (st : State) (ty : Ty) (op : UnOp)
    (a : Expr) (va v : Val) (st1 : State)
    (ha : evalNGExpr p st a = some (va, st1))
    (ho : evalUn op va = .ok v) :
    evalNGExpr p st (.unop s100 ty op a) = some (v, st1) := by
  simp [evalNGExpr, ha, ho]

private theorem evalNG_deref (p : Program) (st : State) (ty : Ty)
    (a : Expr) (va v : Val) (st1 : State)
    (ha : evalNGExpr p st a = some (va, st1))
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
    evalNGExpr p st (.deref s100 ty a) = some (v, st1) := by
  cases va with
  | singlePtr d elem =>
      cases hr' : PtrOps.readElem? d elem st1.heap with
      | error f => simp [hr'] at hr
      | ok v' =>
          simp [hr'] at hr
          subst hr
          simp [evalNGExpr, ha, hr']
  | manyPtr d elem =>
      cases hr' : PtrOps.readElem? d elem st1.heap with
      | error f => simp [hr'] at hr
      | ok v' =>
          simp [hr'] at hr
          subst hr
          simp [evalNGExpr, ha, hr']
  | _ => simp at hr

private theorem evalNG_ifE_true (p : Program) (st : State) (ty : Ty)
    (cond thenE elseE : Expr) (st1 : State) (v : Val) (st2 : State)
    (hc : evalNGExpr p st cond = some (.scalar (.bool true), st1))
    (hbr : evalNGExpr p st1 thenE = some (v, st2)) :
    evalNGExpr p st (.ifE s100 ty cond thenE elseE) = some (v, st2) := by
  simp [evalNGExpr, Val.asBool?, hc, hbr]

private theorem evalNG_ifE_false (p : Program) (st : State) (ty : Ty)
    (cond thenE elseE : Expr) (st1 : State) (v : Val) (st2 : State)
    (hc : evalNGExpr p st cond = some (.scalar (.bool false), st1))
    (hbr : evalNGExpr p st1 elseE = some (v, st2)) :
    evalNGExpr p st (.ifE s100 ty cond thenE elseE) = some (v, st2) := by
  simp [evalNGExpr, Val.asBool?, hc, hbr]

private theorem evalCast_intCast_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .intCast Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hi]

private theorem evalCast_ascribe_u64_usize (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .ascribe Ty.usize (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Ty.usize, hi]

private theorem evalCast_ascribe_u64_u64 (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Ty.u64, hi]

private theorem evalCast_ascribe_i16_u64 (i : Nat) (hi : i < 2 ^ 64) :
    evalCast .ascribe Ty.u64 (.scalar (.int false 16 i)) =
      .ok (.scalar (.int false 64 i)) := by
  simp [evalCast, Ty.u64, hi]

private theorem evalCast_ptrCast_vec16 (i : Nat) :
    evalCast .ptrCast (.ptr true (.vector 16 Ty.u8))
        (.manyPtr (numGrammarPtrAt i) Ty.u8) =
      .ok (.singlePtr (numGrammarVecPtr i) (.vector 16 Ty.u8)) := by
  simp [evalCast, Ty.toCoreTy?, numGrammarPtrAt, numGrammarVecPtr]

private theorem evalCast_ascribe_vec16Ptr (i : Nat) :
    evalCast .ascribe (.ptr true (.vector 16 Ty.u8))
        (.singlePtr (numGrammarVecPtr i) (.vector 16 Ty.u8)) =
      .ok (.singlePtr (numGrammarVecPtr i) (.vector 16 Ty.u8)) := by
  have hty : (Ty.vector 16 Ty.u8 == Ty.vector 16 Ty.u8) = true :=
    ty_beq_self (.vector 16 Ty.u8)
  simp [evalCast, numGrammarVecPtr, hty]

private theorem evalCast_ascribe_vec16 (xs : List Val) (hxs : xs.length = 16) :
    evalCast .ascribe (.vector 16 Ty.u8) (.vector Ty.u8 xs) =
      .ok (.vector Ty.u8 xs) := by
  have hself : (Ty.vector 16 Ty.u8 == Ty.vector 16 Ty.u8) = true :=
    ty_beq_self (.vector 16 Ty.u8)
  simp [evalCast, Val.hasTy, Val.ty?, hxs, hself]

private theorem evalBin_add_ptr_many (d : PtrDesc) (e : Ty) (n : Nat)
    (he : e.elemAddOK = true) (hs : e.byteSize? = some d.elem.bytes) :
    evalBin .add (.manyPtr d e) (.scalar (.int false 64 n)) =
      match PtrOps.add? d n with
      | some d' => .ok (.manyPtr d' e)
      | none => .error .overflow := by
  unfold evalBin
  simp [he, hs]
  cases h : PtrOps.add? d n <;> rfl

private theorem add_numGrammarPtr (i : Nat) (hi : i < 2 ^ 64) :
    PtrOps.add? numGrammarPtr i = some (numGrammarPtrAt i) := by
  have hle : i ≤ Zjson.Core.SliceDesc.maxUsize := by
    have hm : Zjson.Core.SliceDesc.maxUsize = 2 ^ 64 - 1 := rfl
    rw [hm]
    omega
  simp [PtrOps.add?, numGrammarPtr, numGrammarPtrAt, hle]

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

private theorem evalBin_eq_u8 (a b : Nat) :
    evalBin .eq (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

private theorem evalBin_ne_u8 (a b : Nat) :
    evalBin .ne (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, val_int_ne_decide]

private theorem evalBin_eq_u16 (a b : Nat) :
    evalBin .eq (.scalar (.int false 16 a)) (.scalar (.int false 16 b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

private theorem evalBin_ne_u16 (a b : Nat) :
    evalBin .ne (.scalar (.int false 16 a)) (.scalar (.int false 16 b)) =
      .ok (.scalar (.bool (decide (a ≠ b)))) := by
  simp [evalBin, val_int_ne_decide]

private theorem evalBin_eq_u64 (a b : Nat) :
    evalBin .eq (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (a = b)))) := by
  simp [evalBin, val_int_eq_decide]

private theorem evalBin_ne_u64 (a b : Nat) :
    evalBin .ne (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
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

private theorem evalBin_gt_u64 (a b : Nat) :
    evalBin .gt (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (b < a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_ge_u64 (a b : Nat) :
    evalBin .ge (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.bool (decide (b ≤ a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_ge_u8 (a b : Nat) :
    evalBin .ge (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (b ≤ a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_le_u8 (a b : Nat) :
    evalBin .le (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a ≤ b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_lt_u8 (a b : Nat) :
    evalBin .lt (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (a < b)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_gt_u8 (a b : Nat) :
    evalBin .gt (.scalar (.int false 8 a)) (.scalar (.int false 8 b)) =
      .ok (.scalar (.bool (decide (b < a)))) := by
  simp [evalBin, Val.asNat?]

private theorem evalBin_add_u64 (a b : Nat) (h : a + b < 2 ^ 64) :
    evalBin .add (.scalar (.int false 64 a)) (.scalar (.int false 64 b)) =
      .ok (.scalar (.int false 64 (a + b))) := by
  simp [evalBin, Val.ty?, Val.asNat?, Val.ofIntAt?, SVal.ofIntAt?, h]

private theorem evalBin_and_u16 (a b : Nat) :
    evalBin .bitAnd (.scalar (.int false 16 a)) (.scalar (.int false 16 b)) =
      .ok (.scalar (.int false 16 (a &&& b))) := by
  simp [evalBin, Val.ty?, Val.asNat?]

private theorem evalBin_and_bool (a b : Bool) :
    evalBin .and (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a && b))) := by
  simp [evalBin, Val.asBool?]

private theorem evalBin_or_bool (a b : Bool) :
    evalBin .or (.scalar (.bool a)) (.scalar (.bool b)) =
      .ok (.scalar (.bool (a || b))) := by
  simp [evalBin, Val.asBool?]

private theorem evalUn_bitNot_u16 (a : Nat) (ha : a < 2 ^ 16) :
    evalUn .bitNot (.scalar (.int false 16 a)) =
      .ok (.scalar (.int false 16 (0xFFFF - a))) := by
  have h := evalUn_bitNot_spec 16 a (by decide) ha
  simpa [h]

private theorem replicate_eq_map_range_val (n : Nat) (a : Val) :
    List.replicate n a = (List.range n).map (fun _ => a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.replicate_succ, ih]

private theorem zip_map_range (n : Nat) (f g : Nat → Val) :
    ((List.range n).map f).zip ((List.range n).map g) =
      (List.range n).map (fun i => (f i, g i)) := by
  induction n generalizing f g with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def,
        ih (fun i => f (Nat.succ i)) (fun i => g (Nat.succ i))]

private theorem zip_map_range_replicate (n : Nat) (f : Nat → Val) (a : Val) :
    ((List.range n).map f).zip (List.replicate n a) =
      (List.range n).map (fun i => (f i, a)) := by
  rw [replicate_eq_map_range_val]
  exact zip_map_range n f (fun _ => a)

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
      simp [List.mapM_cons, List.map_cons, h0, ih']

private theorem vectorLaneMap2_ge_u8 (n : Nat) (g : Nat → Nat) (c : Nat) :
    vectorLaneMap2 (vectorCmpLane .ge)
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i)))
      (List.replicate n (Val.scalar (.int false 8 c))) =
    some ((List.range n).map fun i => Val.scalar (.bool (decide (c ≤ g i)))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i))).length =
      (List.replicate n (Val.scalar (.int false 8 c))).length := by simp
  simp only [hlen, if_true]
  rw [zip_map_range_replicate n (fun i => Val.scalar (.int false 8 (g i)))
    (Val.scalar (.int false 8 c))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.int false 8 (g i)), Val.scalar (.int false 8 c)))
    (fun p => vectorCmpLane .ge p.1 p.2)
    (fun i => Val.scalar (.bool (decide (c ≤ g i))))
  intro i hi
  simp [vectorCmpLane, Val.asNat?]

private theorem vectorLaneMap2_le_u8 (n : Nat) (g : Nat → Nat) (c : Nat) :
    vectorLaneMap2 (vectorCmpLane .le)
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i)))
      (List.replicate n (Val.scalar (.int false 8 c))) =
    some ((List.range n).map fun i => Val.scalar (.bool (decide (g i ≤ c)))) := by
  unfold vectorLaneMap2
  have hlen :
      ((List.range n).map fun i => Val.scalar (.int false 8 (g i))).length =
      (List.replicate n (Val.scalar (.int false 8 c))).length := by simp
  simp only [hlen, if_true]
  rw [zip_map_range_replicate n (fun i => Val.scalar (.int false 8 (g i)))
    (Val.scalar (.int false 8 c))]
  apply mapM_range_map n
    (fun i => (Val.scalar (.int false 8 (g i)), Val.scalar (.int false 8 c)))
    (fun p => vectorCmpLane .le p.1 p.2)
    (fun i => Val.scalar (.bool (decide (g i ≤ c))))
  intro i hi
  simp [vectorCmpLane, Val.asNat?]

private theorem vectorBoolNatAux_range_bool (offset n : Nat) (f : Nat → Bool) :
    vectorBoolNatAux offset
        ((List.range n).map (fun i => Val.scalar (.bool (f i)))) =
      some (((List.range n).map
        fun i => if f i then 2 ^ (offset + i) else 0).sum) := by
  induction n generalizing offset f with
  | zero => simp [vectorBoolNatAux]
  | succ k ih =>
      have hmapL :
          ((List.range (k + 1)).map (fun i => Val.scalar (.bool (f i)))) =
          Val.scalar (.bool (f 0)) ::
            ((List.range k).map fun i => Val.scalar (.bool (f (i + 1)))) := by
        rw [List.range_succ_eq_map]
        simp [List.map_map, Function.comp_def]
      have hsumR :
          ((List.range (k + 1)).map
            (fun i => if f i then 2 ^ (offset + i) else 0)).sum =
          (if f 0 then 2 ^ offset else 0) +
            ((List.range k).map
              (fun i => if f (i + 1) then 2 ^ (offset + (i + 1)) else 0)).sum := by
        rw [List.range_succ_eq_map]
        simp [List.map_map, Function.comp_def]
      have hih := ih (offset + 1) (fun i => f (i + 1))
      have htailEq :
          ((List.range k).map
            (fun i => if f (i + 1) then 2 ^ (offset + (i + 1)) else 0)) =
          ((List.range k).map
            (fun i => if f (i + 1) then 2 ^ (offset + 1 + i) else 0)) := by
        apply List.map_congr_left
        intro i hi
        have hp : offset + (i + 1) = offset + 1 + i := by omega
        rw [hp]
      rw [hmapL, hsumR]
      simp only [vectorBoolNatAux]
      rw [hih]
      cases f 0 <;> simp [htailEq]

private def ngBoolLanes (f : Nat → Bool) : List Val :=
  (List.range 16).map fun j => .scalar (.bool (f j))

private def ngByteLanes (pbytes : Nat → UInt8) (off : Nat) : List Val :=
  (List.range 16).map fun j => .scalar (.int false 8 (pbytes (off + j)).toNat)

private def ngGePred (pbytes : Nat → UInt8) (off j : Nat) : Bool :=
  decide (0x30 ≤ (pbytes (off + j)).toNat)

private def ngLePred (pbytes : Nat → UInt8) (off j : Nat) : Bool :=
  decide ((pbytes (off + j)).toNat ≤ 0x39)

private theorem ngLanes_eq_byteLanes (pbytes : Nat → UInt8) (off : Nat) :
    ngLanes pbytes off = ngByteLanes pbytes off := rfl

private theorem vectorBoolNat_ngBoolLanes (f : Nat → Bool) :
    vectorBoolNat (ngBoolLanes f) =
      some (ngSumMask f 16) := by
  unfold vectorBoolNat ngBoolLanes ngSumMask
  simpa [Nat.zero_add] using vectorBoolNatAux_range_bool 0 16 f

/-! ## The parameter environment and loop state -/

private def ngParams (n : Nat) : Env :=
  [⟨0, ngPVal, .const⟩, ⟨1, numGrammarNVal n, .const⟩,
   ⟨2, numGrammarErrpVal, .const⟩]

private def ngEnv (n : Nat) (extra : Env) (i : Nat) : Env :=
  extra ++ ⟨3, .scalar (.int false 64 i), .var⟩ :: ngParams n

private def ngExtraOk (extra : Env) : Prop :=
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

private theorem ngExtraOk_cons {id : LocalId} {v : Val} {m : Mutability}
    {extra : Env} (h : ngExtraOk extra)
    (h0 : id ≠ 0) (h1 : id ≠ 1) (h2 : id ≠ 2) (h3 : id ≠ 3) :
    ngExtraOk (⟨id, v, m⟩ :: extra) := by
  obtain ⟨h0', h1', h2', h3'⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Env.lookup, *]

private theorem ngEnv_lookup0 (n : Nat) (extra : Env) (i : Nat)
    (h : ngExtraOk extra) :
    Env.lookup (ngEnv n extra i) 0 = some ⟨0, ngPVal, .const⟩ := by
  obtain ⟨h0, _, _, _⟩ := h
  simp [ngEnv, lookup_append, h0, ngParams, Env.lookup]

private theorem ngEnv_lookup1 (n : Nat) (extra : Env) (i : Nat)
    (h : ngExtraOk extra) :
    Env.lookup (ngEnv n extra i) 1 = some ⟨1, numGrammarNVal n, .const⟩ := by
  obtain ⟨_, h1, _, _⟩ := h
  simp [ngEnv, lookup_append, h1, ngParams, Env.lookup]

private theorem ngEnv_lookup2 (n : Nat) (extra : Env) (i : Nat)
    (h : ngExtraOk extra) :
    Env.lookup (ngEnv n extra i) 2 = some ⟨2, numGrammarErrpVal, .const⟩ := by
  obtain ⟨_, _, h2, _⟩ := h
  simp [ngEnv, lookup_append, h2, ngParams, Env.lookup]

private theorem ngEnv_lookup3 (n : Nat) (extra : Env) (i : Nat)
    (h : ngExtraOk extra) :
    Env.lookup (ngEnv n extra i) 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩ := by
  obtain ⟨_, _, _, h3⟩ := h
  simp [ngEnv, lookup_append, h3, ngParams, Env.lookup]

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

private theorem ngEnv_assign (n : Nat) (extra : Env) (i j : Nat)
    (h : ngExtraOk extra) :
    Env.assign? (ngEnv n extra i) 3 (.scalar (.int false 64 j)) =
      .ok (ngEnv n extra j) := by
  obtain ⟨_, _, _, h3⟩ := h
  have hbase :
      Env.assign? (ngEnv n extra i) 3
          (.scalar (.int false 64 j)) =
        match Env.assign?
            (⟨3, .scalar (.int false 64 i), .var⟩ :: ngParams n) 3
            (.scalar (.int false 64 j)) with
        | .ok b' => .ok (extra ++ b')
        | .error e => .error e := by
    unfold ngEnv
    exact env_assign_append extra
      (⟨3, .scalar (.int false 64 i), .var⟩ :: ngParams n) 3
      (.scalar (.int false 64 j)) h3
  rw [hbase]
  simp [ngParams, Env.assign?, ngEnv]

private def ngState (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat) :
    State :=
  { env := ngEnv n extra i
    heap := numGrammarStartHeap pbytes n
    defers := []
    nextAlloc := 0 }

private def ngFailState (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (w : Nat) : State :=
  { ngState pbytes n extra w with heap := numGrammarErrpHeapWith pbytes n w }

private theorem ngState_defers (pbytes) (n) (extra) (i) :
    (ngState pbytes n extra i).defers = [] := rfl

private theorem ngState_nextAlloc (pbytes) (n) (extra) (i) :
    (ngState pbytes n extra i).nextAlloc = 0 := rfl

private theorem ngFailState_defers (pbytes) (n) (extra) (w) :
    (ngFailState pbytes n extra w).defers = [] := rfl

private theorem ngFailState_nextAlloc (pbytes) (n) (extra) (w) :
    (ngFailState pbytes n extra w).nextAlloc = 0 := rfl

private theorem ngState_lookup0 (pbytes) (n) (extra) (i)
    (h : ngExtraOk extra) :
    Env.lookup (ngState pbytes n extra i).env 0 =
      some ⟨0, ngPVal, .const⟩ :=
  ngEnv_lookup0 n extra i h

private theorem ngState_lookup1 (pbytes) (n) (extra) (i)
    (h : ngExtraOk extra) :
    Env.lookup (ngState pbytes n extra i).env 1 =
      some ⟨1, numGrammarNVal n, .const⟩ :=
  ngEnv_lookup1 n extra i h

private theorem ngState_lookup2 (pbytes) (n) (extra) (i)
    (h : ngExtraOk extra) :
    Env.lookup (ngState pbytes n extra i).env 2 =
      some ⟨2, numGrammarErrpVal, .const⟩ :=
  ngEnv_lookup2 n extra i h

private theorem decide_and_bool (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem decide_or_bool (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∨ Q) = (decide P || decide Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem decide_not_bool (P : Prop) [Decidable P] :
    decide (¬ P) = !decide P := by
  by_cases hp : P <;> simp [hp]

private theorem evalNG_intLit_u8 (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 8) :
    evalNGExpr p st (.intLit s100 Ty.u8 b) =
      some (.scalar (.int false 8 b), st) :=
  evalNG_intLit p st Ty.u8 b _ (by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hb])

private theorem evalNG_intLit_u16 (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 16) :
    evalNGExpr p st (.intLit s100 Ty.u16 b) =
      some (.scalar (.int false 16 b), st) :=
  evalNG_intLit p st Ty.u16 b _ (by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hb])

private theorem evalNG_intLit_u64 (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 64) :
    evalNGExpr p st (.intLit s100 Ty.u64 b) =
      some (.scalar (.int false 64 b), st) :=
  evalNG_intLit p st Ty.u64 b _ (by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hb])

private theorem evalNG_intLit_usize (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 64) :
    evalNGExpr p st (.intLit s100 Ty.usize b) =
      some (.scalar (.int false 64 b), st) :=
  evalNG_intLit p st Ty.usize b _ (by
    simp [Val.ofIntAt?, SVal.ofIntAt?, Ty.usize, hb])

private theorem evalNG_pIndexConst (p : Program) (pbytes : Nat → UInt8)
    (n k : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hk : k < n + 16) (hk64 : k < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩) :
    evalNGExpr p st (.index s100 Ty.u8 ngP (.intLit s100 Ty.usize k)) =
      some (.scalar (.int false 8 (pbytes k).toNat), st) := by
  have hp : evalNGExpr p st ngP = some (ngPVal, st) := by
    simpa [ngP] using
      evalNG_local p st 0 (.manyPtr true Ty.u8) ⟨0, ngPVal, .const⟩ h0
  have hi : evalNGExpr p st (.intLit s100 Ty.usize k) =
      some (.scalar (.int false 64 k), st) :=
    evalNG_intLit_usize p st k hk64
  have hev : evalIndex st.heap ngPVal (.scalar (.int false 64 k)) =
      .ok (.scalar (.int false 8 (pbytes k).toNat)) := by
    rw [hheap]
    simp [evalIndex, Val.asNat?, ngPVal, ngReadValByte pbytes n k hk,
      liftAccessExcept]
  simpa using evalNG_index p st Ty.u8 ngP (.intLit s100 Ty.usize k)
    ngPVal (.scalar (.int false 64 k))
    (.scalar (.int false 8 (pbytes k).toNat)) st st
    hp hi hev

private theorem evalNG_pAtI (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngPAtI =
      some (.scalar (.int false 8 (pbytes i).toNat), st) := by
  have hp : evalNGExpr p st ngP = some (ngPVal, st) := by
    simpa [ngP] using
      evalNG_local p st 0 (.manyPtr true Ty.u8) ⟨0, ngPVal, .const⟩ h0
  have hl : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hcast : evalNGExpr p st (.cast s100 .intCast Ty.usize ngI) =
      some (.scalar (.int false 64 i), st) :=
    evalNG_cast p st .intCast Ty.usize ngI
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hl (evalCast_intCast_u64_usize i hi64)
  have hev : evalIndex st.heap ngPVal (.scalar (.int false 64 i)) =
      .ok (.scalar (.int false 8 (pbytes i).toNat)) := by
    rw [hheap]
    have hk : i < n + 16 := by omega
    simp [evalIndex, Val.asNat?, ngPVal, ngReadValByte pbytes n i hk,
      liftAccessExcept]
  have hind := evalNG_index p st Ty.u8 ngP
    (.cast s100 .intCast Ty.usize ngI) ngPVal (.scalar (.int false 64 i))
    (.scalar (.int false 8 (pbytes i).toNat)) st st hp hcast hev
  simpa [ngPAtI] using hind

private theorem evalNG_cond2 (p : Program) (pbytes : Nat → UInt8)
    (n : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩) :
    evalNGExpr p st ngCond2 =
      some (.scalar (.bool
        (decide (0 < n) && decide ((pbytes 0).toNat = 0x2D))), st) := by
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hz : evalNGExpr p st (.intLit s100 Ty.u64 0) =
      some (.scalar (.int false 64 0), st) :=
    evalNG_intLit_u64 p st 0 (by decide)
  have hgt := evalNG_binop p st .bool .gt ngN (.intLit s100 Ty.u64 0)
    (.scalar (.int false 64 n)) (.scalar (.int false 64 0))
    (.scalar (.bool (decide (0 < n)))) st st hn hz (evalBin_gt_u64 n 0)
  have hp0 : evalNGExpr p st
      (.index s100 Ty.u8 ngP (.intLit s100 Ty.usize 0)) =
      some (.scalar (.int false 8 (pbytes 0).toNat), st) :=
    evalNG_pIndexConst p pbytes n 0 st hheap (by omega) (by decide) h0
  have hc : evalNGExpr p st (.intLit s100 Ty.u8 0x2D) =
      some (.scalar (.int false 8 0x2D), st) :=
    evalNG_intLit_u8 p st 0x2D (by decide)
  have heq := evalNG_binop p st .bool .eq
    (.index s100 Ty.u8 ngP (.intLit s100 Ty.usize 0))
    (.intLit s100 Ty.u8 0x2D)
    (.scalar (.int false 8 (pbytes 0).toNat))
    (.scalar (.int false 8 0x2D))
    (.scalar (.bool (decide ((pbytes 0).toNat = 0x2D)))) st st hp0 hc
    (evalBin_eq_u8 (pbytes 0).toNat 0x2D)
  have hand := evalNG_binop p st .bool .and
    (.binop s100 .bool .gt ngN (.intLit s100 Ty.u64 0))
    (.binop s100 .bool .eq
      (.index s100 Ty.u8 ngP (.intLit s100 Ty.usize 0))
      (.intLit s100 Ty.u8 0x2D))
    (.scalar (.bool (decide (0 < n))))
    (.scalar (.bool (decide ((pbytes 0).toNat = 0x2D))))
    (.scalar (.bool
      (decide (0 < n) && decide ((pbytes 0).toNat = 0x2D)))) st st hgt heq
    (evalBin_and_bool _ _)
  simpa [ngCond2] using hand

private theorem evalNG_cond3 (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi1 : i + 1 < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond3 =
      some (.scalar (.bool
        ((decide (i < n) && decide ((pbytes i).toNat = 0x30)) &&
          decide (i + 1 = n))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalNG_binop p st .bool .lt ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn (evalBin_lt_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin (by omega) h0 h3
  have hc0 : evalNGExpr p st (.intLit s100 Ty.u8 0x30) =
      some (.scalar (.int false 8 0x30), st) :=
    evalNG_intLit_u8 p st 0x30 (by decide)
  have heqz := evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x30)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x30))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x30)))) st st hpat hc0
    (evalBin_eq_u8 (pbytes i).toNat 0x30)
  have hand1 := evalNG_binop p st .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x30))
    (.scalar (.bool (decide (i < n))))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x30))))
    (.scalar (.bool
      (decide (i < n) && decide ((pbytes i).toNat = 0x30)))) st st hlt heqz
    (evalBin_and_bool _ _)
  have h1lit : evalNGExpr p st (.intLit s100 Ty.u64 1) =
      some (.scalar (.int false 64 1), st) :=
    evalNG_intLit_u64 p st 1 (by decide)
  have hadd := evalNG_binop p st Ty.u64 .add ngI (.intLit s100 Ty.u64 1)
    (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
    (.scalar (.int false 64 (i + 1))) st st hi h1lit
    (evalBin_add_u64 i 1 (by omega))
  have heqn := evalNG_binop p st .bool .eq
    (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1)) ngN
    (.scalar (.int false 64 (i + 1))) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i + 1 = n)))) st st hadd hn
    (evalBin_eq_u64 (i + 1) n)
  have hand2 := evalNG_binop p st .bool .and
    (.binop s100 .bool .and
      (.binop s100 .bool .lt ngI ngN)
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x30)))
    (.binop s100 .bool .eq
      (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1)) ngN)
    (.scalar (.bool
      (decide (i < n) && decide ((pbytes i).toNat = 0x30))))
    (.scalar (.bool (decide (i + 1 = n))))
    (.scalar (.bool
      ((decide (i < n) && decide ((pbytes i).toNat = 0x30)) &&
        decide (i + 1 = n)))) st st hand1 heqn (evalBin_and_bool _ _)
  simpa [ngCond3] using hand2

private theorem evalNG_cond4 (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond4 =
      some (.scalar (.bool
        ((decide (i < n) && decide (0x31 ≤ (pbytes i).toNat)) &&
          decide ((pbytes i).toNat ≤ 0x39))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalNG_binop p st .bool .lt ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn (evalBin_lt_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h31 : evalNGExpr p st (.intLit s100 Ty.u8 0x31) =
      some (.scalar (.int false 8 0x31), st) :=
    evalNG_intLit_u8 p st 0x31 (by decide)
  have hge := evalNG_binop p st .bool .ge ngPAtI (.intLit s100 Ty.u8 0x31)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x31))
    (.scalar (.bool (decide (0x31 ≤ (pbytes i).toNat)))) st st hpat h31
    (evalBin_ge_u8 (pbytes i).toNat 0x31)
  have hand1 := evalNG_binop p st .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x31))
    (.scalar (.bool (decide (i < n))))
    (.scalar (.bool (decide (0x31 ≤ (pbytes i).toNat))))
    (.scalar (.bool
      (decide (i < n) && decide (0x31 ≤ (pbytes i).toNat)))) st st hlt hge
    (evalBin_and_bool _ _)
  have h39 : evalNGExpr p st (.intLit s100 Ty.u8 0x39) =
      some (.scalar (.int false 8 0x39), st) :=
    evalNG_intLit_u8 p st 0x39 (by decide)
  have hle := evalNG_binop p st .bool .le ngPAtI (.intLit s100 Ty.u8 0x39)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x39))
    (.scalar (.bool (decide ((pbytes i).toNat ≤ 0x39)))) st st hpat h39
    (evalBin_le_u8 (pbytes i).toNat 0x39)
  have hand2 := evalNG_binop p st .bool .and
    (.binop s100 .bool .and
      (.binop s100 .bool .lt ngI ngN)
      (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x31)))
    (.binop s100 .bool .le ngPAtI (.intLit s100 Ty.u8 0x39))
    (.scalar (.bool
      (decide (i < n) && decide (0x31 ≤ (pbytes i).toNat))))
    (.scalar (.bool (decide ((pbytes i).toNat ≤ 0x39))))
    (.scalar (.bool
      ((decide (i < n) && decide (0x31 ≤ (pbytes i).toNat)) &&
        decide ((pbytes i).toNat ≤ 0x39)))) st st hand1 hle
    (evalBin_and_bool _ _)
  simpa [ngCond4] using hand2

private theorem evalNG_condInner (p : Program) (n i r : Nat) (st : State)
    (hi64 : i < 2 ^ 64) (hr64 : r < 2 ^ 64) (hsafe : i + r < 2 ^ 64)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩)
    (h9 : Env.lookup st.env 9 =
      some ⟨9, .scalar (.int false 64 r), .const⟩) :
    evalNGExpr p st ngCondInner =
      some (.scalar (.bool (decide (i + r = n))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hr : evalNGExpr p st ngRunLocal =
      some (.scalar (.int false 64 r), st) := by
    simpa [ngRunLocal] using
      evalNG_local p st 9 Ty.u64
        ⟨9, .scalar (.int false 64 r), .const⟩ h9
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hadd := evalNG_binop p st Ty.u64 .add ngI ngRunLocal
    (.scalar (.int false 64 i)) (.scalar (.int false 64 r))
    (.scalar (.int false 64 (i + r))) st st hi hr
    (evalBin_add_u64 i r hsafe)
  have heq := evalNG_binop p st .bool .eq
    (.binop s100 Ty.u64 .add ngI ngRunLocal) ngN
    (.scalar (.int false 64 (i + r))) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i + r = n)))) st st hadd hn
    (evalBin_eq_u64 (i + r) n)
  simpa [ngCondInner] using heq

private theorem evalNG_cond6 (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond6 =
      some (.scalar (.bool
        (decide (i < n) && decide ((pbytes i).toNat = 0x2D))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalNG_binop p st .bool .lt ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn (evalBin_lt_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h2d : evalNGExpr p st (.intLit s100 Ty.u8 0x2D) =
      some (.scalar (.int false 8 0x2D), st) :=
    evalNG_intLit_u8 p st 0x2D (by decide)
  have heq := evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2D)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x2D))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2D)))) st st hpat h2d
    (evalBin_eq_u8 (pbytes i).toNat 0x2D)
  have hand := evalNG_binop p st .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2D))
    (.scalar (.bool (decide (i < n))))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2D))))
    (.scalar (.bool
      (decide (i < n) && decide ((pbytes i).toNat = 0x2D)))) st st hlt heq
    (evalBin_and_bool _ _)
  simpa [ngCond6] using hand

private theorem evalNG_cond7 (p : Program) (n i : Nat) (st : State)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond7 =
      some (.scalar (.bool (decide (n ≤ i))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  simpa [ngCond7] using
    evalNG_binop p st .bool .ge ngI ngN
      (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
      (.scalar (.bool (decide (n ≤ i)))) st st hi hn
      (evalBin_ge_u64 i n)

private theorem evalNG_cond8 (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond8 =
      some (.scalar (.bool (decide ((pbytes i).toNat = 0x30))), st) := by
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h30 : evalNGExpr p st (.intLit s100 Ty.u8 0x30) =
      some (.scalar (.int false 8 0x30), st) :=
    evalNG_intLit_u8 p st 0x30 (by decide)
  simpa [ngCond8] using
    evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x30)
      (.scalar (.int false 8 (pbytes i).toNat))
      (.scalar (.int false 8 0x30))
      (.scalar (.bool (decide ((pbytes i).toNat = 0x30)))) st st hpat h30
      (evalBin_eq_u8 (pbytes i).toNat 0x30)

private theorem evalNG_condB (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCondB =
      some (.scalar (.bool
        (decide (0x31 ≤ (pbytes i).toNat) &&
          decide ((pbytes i).toNat ≤ 0x39))), st) := by
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h31 : evalNGExpr p st (.intLit s100 Ty.u8 0x31) =
      some (.scalar (.int false 8 0x31), st) :=
    evalNG_intLit_u8 p st 0x31 (by decide)
  have hge := evalNG_binop p st .bool .ge ngPAtI (.intLit s100 Ty.u8 0x31)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x31))
    (.scalar (.bool (decide (0x31 ≤ (pbytes i).toNat)))) st st hpat h31
    (evalBin_ge_u8 (pbytes i).toNat 0x31)
  have h39 : evalNGExpr p st (.intLit s100 Ty.u8 0x39) =
      some (.scalar (.int false 8 0x39), st) :=
    evalNG_intLit_u8 p st 0x39 (by decide)
  have hle := evalNG_binop p st .bool .le ngPAtI (.intLit s100 Ty.u8 0x39)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x39))
    (.scalar (.bool (decide ((pbytes i).toNat ≤ 0x39)))) st st hpat h39
    (evalBin_le_u8 (pbytes i).toNat 0x39)
  have hand := evalNG_binop p st .bool .and
    (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x31))
    (.binop s100 .bool .le ngPAtI (.intLit s100 Ty.u8 0x39))
    (.scalar (.bool (decide (0x31 ≤ (pbytes i).toNat))))
    (.scalar (.bool (decide ((pbytes i).toNat ≤ 0x39))))
    (.scalar (.bool
      (decide (0x31 ≤ (pbytes i).toNat) &&
        decide ((pbytes i).toNat ≤ 0x39)))) st st hge hle
    (evalBin_and_bool _ _)
  simpa [ngCondB] using hand

private theorem evalNG_condLoop (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCondLoop =
      some (.scalar (.bool
        (decide (i < n) && ngIsDigit (pbytes i))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalNG_binop p st .bool .lt ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn (evalBin_lt_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h30 : evalNGExpr p st (.intLit s100 Ty.u8 0x30) =
      some (.scalar (.int false 8 0x30), st) :=
    evalNG_intLit_u8 p st 0x30 (by decide)
  have hge := evalNG_binop p st .bool .ge ngPAtI (.intLit s100 Ty.u8 0x30)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x30))
    (.scalar (.bool (decide (0x30 ≤ (pbytes i).toNat)))) st st hpat h30
    (evalBin_ge_u8 (pbytes i).toNat 0x30)
  have hand1 := evalNG_binop p st .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x30))
    (.scalar (.bool (decide (i < n))))
    (.scalar (.bool (decide (0x30 ≤ (pbytes i).toNat))))
    (.scalar (.bool
      (decide (i < n) && decide (0x30 ≤ (pbytes i).toNat)))) st st hlt hge
    (evalBin_and_bool _ _)
  have h39 : evalNGExpr p st (.intLit s100 Ty.u8 0x39) =
      some (.scalar (.int false 8 0x39), st) :=
    evalNG_intLit_u8 p st 0x39 (by decide)
  have hle := evalNG_binop p st .bool .le ngPAtI (.intLit s100 Ty.u8 0x39)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x39))
    (.scalar (.bool (decide ((pbytes i).toNat ≤ 0x39)))) st st hpat h39
    (evalBin_le_u8 (pbytes i).toNat 0x39)
  have hand2 := evalNG_binop p st .bool .and
    (.binop s100 .bool .and
      (.binop s100 .bool .lt ngI ngN)
      (.binop s100 .bool .ge ngPAtI (.intLit s100 Ty.u8 0x30)))
    (.binop s100 .bool .le ngPAtI (.intLit s100 Ty.u8 0x39))
    (.scalar (.bool
      (decide (i < n) && decide (0x30 ≤ (pbytes i).toNat))))
    (.scalar (.bool (decide ((pbytes i).toNat ≤ 0x39))))
    (.scalar (.bool
      ((decide (i < n) && decide (0x30 ≤ (pbytes i).toNat)) &&
        decide ((pbytes i).toNat ≤ 0x39)))) st st hand1 hle
    (evalBin_and_bool _ _)
  have hrel : ((decide (i < n) && decide (0x30 ≤ (pbytes i).toNat)) &&
        decide ((pbytes i).toNat ≤ 0x39)) =
      (decide (i < n) && ngIsDigit (pbytes i)) := by
    unfold ngIsDigit
    rw [decide_and_bool (0x30 ≤ (pbytes i).toNat)
        ((pbytes i).toNat ≤ 0x39)]
    simp [Bool.and_assoc]
  rw [hrel] at hand2
  simpa [ngCondLoop] using hand2

private theorem evalNG_cond9 (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond9 =
      some (.scalar (.bool
        (decide (i < n) && decide ((pbytes i).toNat = 0x2E))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalNG_binop p st .bool .lt ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn (evalBin_lt_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h2e : evalNGExpr p st (.intLit s100 Ty.u8 0x2E) =
      some (.scalar (.int false 8 0x2E), st) :=
    evalNG_intLit_u8 p st 0x2E (by decide)
  have heq := evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2E)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x2E))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2E)))) st st hpat h2e
    (evalBin_eq_u8 (pbytes i).toNat 0x2E)
  have hand := evalNG_binop p st .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2E))
    (.scalar (.bool (decide (i < n))))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2E))))
    (.scalar (.bool
      (decide (i < n) && decide ((pbytes i).toNat = 0x2E)))) st st hlt heq
    (evalBin_and_bool _ _)
  simpa [ngCond9] using hand

private theorem evalNG_condD (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCondD =
      some (.scalar (.bool
        ((decide (n ≤ i) || decide ((pbytes i).toNat < 0x30)) ||
          decide (0x39 < (pbytes i).toNat))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hgei := evalNG_binop p st .bool .ge ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (n ≤ i)))) st st hi hn (evalBin_ge_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h30 : evalNGExpr p st (.intLit s100 Ty.u8 0x30) =
      some (.scalar (.int false 8 0x30), st) :=
    evalNG_intLit_u8 p st 0x30 (by decide)
  have hlt := evalNG_binop p st .bool .lt ngPAtI (.intLit s100 Ty.u8 0x30)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x30))
    (.scalar (.bool (decide ((pbytes i).toNat < 0x30)))) st st hpat h30
    (evalBin_lt_u8 (pbytes i).toNat 0x30)
  have hor1 := evalNG_binop p st .bool .or
    (.binop s100 .bool .ge ngI ngN)
    (.binop s100 .bool .lt ngPAtI (.intLit s100 Ty.u8 0x30))
    (.scalar (.bool (decide (n ≤ i))))
    (.scalar (.bool (decide ((pbytes i).toNat < 0x30))))
    (.scalar (.bool
      (decide (n ≤ i) || decide ((pbytes i).toNat < 0x30)))) st st hgei hlt
    (evalBin_or_bool _ _)
  have h39 : evalNGExpr p st (.intLit s100 Ty.u8 0x39) =
      some (.scalar (.int false 8 0x39), st) :=
    evalNG_intLit_u8 p st 0x39 (by decide)
  have hgt := evalNG_binop p st .bool .gt ngPAtI (.intLit s100 Ty.u8 0x39)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x39))
    (.scalar (.bool (decide (0x39 < (pbytes i).toNat)))) st st hpat h39
    (evalBin_gt_u8 (pbytes i).toNat 0x39)
  have hor2 := evalNG_binop p st .bool .or
    (.binop s100 .bool .or
      (.binop s100 .bool .ge ngI ngN)
      (.binop s100 .bool .lt ngPAtI (.intLit s100 Ty.u8 0x30)))
    (.binop s100 .bool .gt ngPAtI (.intLit s100 Ty.u8 0x39))
    (.scalar (.bool
      (decide (n ≤ i) || decide ((pbytes i).toNat < 0x30))))
    (.scalar (.bool (decide (0x39 < (pbytes i).toNat))))
    (.scalar (.bool
      ((decide (n ≤ i) || decide ((pbytes i).toNat < 0x30)) ||
        decide (0x39 < (pbytes i).toNat)))) st st hor1 hgt
    (evalBin_or_bool _ _)
  simpa [ngCondD] using hor2

private theorem evalNG_cond10 (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond10 =
      some (.scalar (.bool
        (decide (i < n) &&
          (decide ((pbytes i).toNat = 0x65) ||
            decide ((pbytes i).toNat = 0x45)))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalNG_binop p st .bool .lt ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn (evalBin_lt_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h65 : evalNGExpr p st (.intLit s100 Ty.u8 0x65) =
      some (.scalar (.int false 8 0x65), st) :=
    evalNG_intLit_u8 p st 0x65 (by decide)
  have h45 : evalNGExpr p st (.intLit s100 Ty.u8 0x45) =
      some (.scalar (.int false 8 0x45), st) :=
    evalNG_intLit_u8 p st 0x45 (by decide)
  have he1 := evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x65)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x65))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x65)))) st st hpat h65
    (evalBin_eq_u8 (pbytes i).toNat 0x65)
  have he2 := evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x45)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x45))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x45)))) st st hpat h45
    (evalBin_eq_u8 (pbytes i).toNat 0x45)
  have hor := evalNG_binop p st .bool .or
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x65))
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x45))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x65))))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x45))))
    (.scalar (.bool
      (decide ((pbytes i).toNat = 0x65) ||
        decide ((pbytes i).toNat = 0x45)))) st st he1 he2
    (evalBin_or_bool _ _)
  have hand := evalNG_binop p st .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .or
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x65))
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x45)))
    (.scalar (.bool (decide (i < n))))
    (.scalar (.bool
      (decide ((pbytes i).toNat = 0x65) ||
        decide ((pbytes i).toNat = 0x45))))
    (.scalar (.bool
      (decide (i < n) &&
        (decide ((pbytes i).toNat = 0x65) ||
          decide ((pbytes i).toNat = 0x45))))) st st hlt hor
    (evalBin_and_bool _ _)
  simpa [ngCond10] using hand

private theorem evalNG_condF (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCondF =
      some (.scalar (.bool
        (decide (i < n) &&
          (decide ((pbytes i).toNat = 0x2B) ||
            decide ((pbytes i).toNat = 0x2D)))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  have hlt := evalNG_binop p st .bool .lt ngI ngN
    (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
    (.scalar (.bool (decide (i < n)))) st st hi hn (evalBin_lt_u64 i n)
  have hpat := evalNG_pAtI p pbytes n i st hheap hin hi64 h0 h3
  have h2b : evalNGExpr p st (.intLit s100 Ty.u8 0x2B) =
      some (.scalar (.int false 8 0x2B), st) :=
    evalNG_intLit_u8 p st 0x2B (by decide)
  have h2d : evalNGExpr p st (.intLit s100 Ty.u8 0x2D) =
      some (.scalar (.int false 8 0x2D), st) :=
    evalNG_intLit_u8 p st 0x2D (by decide)
  have he1 := evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2B)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x2B))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2B)))) st st hpat h2b
    (evalBin_eq_u8 (pbytes i).toNat 0x2B)
  have he2 := evalNG_binop p st .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2D)
    (.scalar (.int false 8 (pbytes i).toNat))
    (.scalar (.int false 8 0x2D))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2D)))) st st hpat h2d
    (evalBin_eq_u8 (pbytes i).toNat 0x2D)
  have hor := evalNG_binop p st .bool .or
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2B))
    (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2D))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2B))))
    (.scalar (.bool (decide ((pbytes i).toNat = 0x2D))))
    (.scalar (.bool
      (decide ((pbytes i).toNat = 0x2B) ||
        decide ((pbytes i).toNat = 0x2D)))) st st he1 he2
    (evalBin_or_bool _ _)
  have hand := evalNG_binop p st .bool .and
    (.binop s100 .bool .lt ngI ngN)
    (.binop s100 .bool .or
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2B))
      (.binop s100 .bool .eq ngPAtI (.intLit s100 Ty.u8 0x2D)))
    (.scalar (.bool (decide (i < n))))
    (.scalar (.bool
      (decide ((pbytes i).toNat = 0x2B) ||
        decide ((pbytes i).toNat = 0x2D))))
    (.scalar (.bool
      (decide (i < n) &&
        (decide ((pbytes i).toNat = 0x2B) ||
          decide ((pbytes i).toNat = 0x2D))))) st st hlt hor
    (evalBin_and_bool _ _)
  simpa [ngCondF] using hand

private theorem evalNG_cond11 (p : Program) (n i : Nat) (st : State)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngCond11 =
      some (.scalar (.bool (decide (i ≠ n))), st) := by
  have hi : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hn : evalNGExpr p st ngN = some (.scalar (.int false 64 n), st) := by
    simpa [ngN] using
      evalNG_local p st 1 Ty.u64
        ⟨1, .scalar (.int false 64 n), .const⟩ h1
  simpa [ngCond11] using
    evalNG_binop p st .bool .ne ngI ngN
      (.scalar (.int false 64 i)) (.scalar (.int false 64 n))
      (.scalar (.bool (decide (i ≠ n)))) st st hi hn
      (evalBin_ne_u64 i n)
private theorem ngState_lookup3 (pbytes) (n) (extra) (i)
    (h : ngExtraOk extra) :
    Env.lookup (ngState pbytes n extra i).env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩ :=
  ngEnv_lookup3 n extra i h
private theorem evalNG_splat16 (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 8) :
    evalNGExpr p st
        (.builtin s100 (.vector 16 Ty.u8) .splat
          [.intLit s100 Ty.u8 b]) =
      some (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 b))), st) := by
  have hval : Val.ofIntAt? Ty.u8 b = some (.scalar (.int false 8 b)) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hb]
  have hty : (Val.scalar (.int false 8 b)).hasTy Ty.u8 = true := by
    simp [Val.hasTy, Val.ty?, ty_beq_self]
  simp [evalNGExpr, hval, hty]

private theorem evalNG_splatCast16 (p : Program) (st : State) (b : Nat)
    (hb : b < 2 ^ 8) :
    evalNGExpr p st
        (.cast s100 .ascribe (.vector 16 Ty.u8)
          (.builtin s100 (.vector 16 Ty.u8) .splat
            [.intLit s100 Ty.u8 b])) =
      some (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 b))), st) := by
  have hs := evalNG_splat16 p st b hb
  have hcast := evalNG_cast p st .ascribe (.vector 16 Ty.u8)
    (.builtin s100 (.vector 16 Ty.u8) .splat [.intLit s100 Ty.u8 b])
    (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 b))))
    (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 b)))) st
    hs (evalCast_ascribe_vec16 (List.replicate 16
      (.scalar (.int false 8 b))) (by simp))
  exact hcast

private theorem evalNG_atInit (p : Program) (pbytes : Nat → UInt8)
    (n i : Nat) (st : State)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    evalNGExpr p st ngAtInit =
      some (Val.manyPtr (numGrammarPtrAt i) Ty.u8, st) := by
  have hp : evalNGExpr p st ngP = some (ngPVal, st) := by
    simpa [ngP] using
      evalNG_local p st 0 (.manyPtr true Ty.u8) ⟨0, ngPVal, .const⟩ h0
  have hl : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hcast1 : evalNGExpr p st (.cast s100 .intCast Ty.usize ngI) =
      some (.scalar (.int false 64 i), st) :=
    evalNG_cast p st .intCast Ty.usize ngI
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hl (evalCast_intCast_u64_usize i hi64)
  have hcast2 : evalNGExpr p st
      (.cast s100 .ascribe Ty.usize (.cast s100 .intCast Ty.usize ngI)) =
      some (.scalar (.int false 64 i), st) :=
    evalNG_cast p st .ascribe Ty.usize
      (.cast s100 .intCast Ty.usize ngI)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 i)) st
      hcast1 (evalCast_ascribe_u64_usize i hi64)
  have haddBin : evalBin .add ngPVal (.scalar (.int false 64 i)) =
      .ok (.manyPtr (numGrammarPtrAt i) Ty.u8) := by
    have h := evalBin_add_ptr_many numGrammarPtr Ty.u8 i (by decide) (by decide)
    rw [add_numGrammarPtr i hi64] at h
    simpa [ngPVal] using h
  have hadd := evalNG_binop p st (.manyPtr true Ty.u8) .add ngP
    (.cast s100 .ascribe Ty.usize (.cast s100 .intCast Ty.usize ngI))
    ngPVal (.scalar (.int false 64 i))
    (.manyPtr (numGrammarPtrAt i) Ty.u8) st st hp hcast2 haddBin
  simpa [ngAtInit] using hadd

private theorem evalNG_vInit (p : Program) (pbytes : Nat → UInt8)
    (n off : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hbound : off + 16 ≤ n + 16)
    (h4 : Env.lookup st.env 4 =
      some ⟨4, .manyPtr (numGrammarPtrAt off) Ty.u8, .const⟩) :
    evalNGExpr p st ngVInit =
      some (Val.vector Ty.u8 (ngLanes pbytes off), st) := by
  have hloc : evalNGExpr p st ngAtLocal =
      some (.manyPtr (numGrammarPtrAt off) Ty.u8, st) := by
    simpa [ngAtLocal] using
      evalNG_local p st 4 (.manyPtr true Ty.u8)
        ⟨4, .manyPtr (numGrammarPtrAt off) Ty.u8, .const⟩ h4
  have hcast1 : evalNGExpr p st
      (.cast s100 .ptrCast ngVPtrTy ngAtLocal) =
      some (.singlePtr (numGrammarVecPtr off) (.vector 16 Ty.u8), st) :=
    evalNG_cast p st .ptrCast ngVPtrTy ngAtLocal
      (.manyPtr (numGrammarPtrAt off) Ty.u8)
      (.singlePtr (numGrammarVecPtr off) (.vector 16 Ty.u8)) st
      hloc (evalCast_ptrCast_vec16 off)
  have hcast2 : evalNGExpr p st
      (.cast s100 .ascribe ngVPtrTy
        (.cast s100 .ptrCast ngVPtrTy ngAtLocal)) =
      some (.singlePtr (numGrammarVecPtr off) (.vector 16 Ty.u8), st) :=
    evalNG_cast p st .ascribe ngVPtrTy
      (.cast s100 .ptrCast ngVPtrTy ngAtLocal)
      (.singlePtr (numGrammarVecPtr off) (.vector 16 Ty.u8))
      (.singlePtr (numGrammarVecPtr off) (.vector 16 Ty.u8)) st
      hcast1 (evalCast_ascribe_vec16Ptr off)
  have hread : PtrOps.readElem? (numGrammarVecPtr off) (.vector 16 Ty.u8)
      st.heap = .ok (.vector Ty.u8 (ngLanes pbytes off)) := by
    rw [hheap]
    simp [PtrOps.readElem?, ngReadVec pbytes n off hbound]
  have hr : (match (Val.singlePtr (numGrammarVecPtr off)
        (.vector 16 Ty.u8) : Val) with
      | .singlePtr d elem =>
          match PtrOps.readElem? d elem st.heap with
          | .ok x => some x
          | .error _ => none
      | .manyPtr d elem =>
          match PtrOps.readElem? d elem st.heap with
          | .ok x => some x
          | .error _ => none
      | _ => none) = some (.vector Ty.u8 (ngLanes pbytes off)) := by
    simp [hread]
  have hd := evalNG_deref p st (.vector 16 Ty.u8)
    (.cast s100 .ascribe ngVPtrTy
      (.cast s100 .ptrCast ngVPtrTy ngAtLocal))
    (.singlePtr (numGrammarVecPtr off) (.vector 16 Ty.u8))
    (.vector Ty.u8 (ngLanes pbytes off)) st hcast2 hr
  simpa [ngVInit] using hd

private theorem evalNG_geInit (p : Program) (pbytes : Nat → UInt8)
    (n off : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hbound : off + 16 ≤ n + 16)
    (h5 : Env.lookup st.env 5 =
      some ⟨5, .vector Ty.u8 (ngLanes pbytes off), .const⟩) :
    evalNGExpr p st ngGeInit =
      some (Val.scalar (SVal.int false 16 (ngGeMask pbytes off)), st) := by
  have hv : evalNGExpr p st ngVLocal =
      some (.vector Ty.u8 (ngLanes pbytes off), st) := by
    simpa [ngVLocal] using
      evalNG_local p st 5 (.vector 16 Ty.u8)
        ⟨5, .vector Ty.u8 (ngLanes pbytes off), .const⟩ h5
  have hs : evalNGExpr p st ngSplat0 =
      some (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 0x30))), st) := by
    simpa [ngSplat0] using evalNG_splatCast16 p st 0x30 (by decide)
  have hlen : (ngLanes pbytes off).length =
      (List.replicate 16 (Val.scalar (SVal.int false 8 0x30))).length := by
    simp [ngLanes]
  have hmap : vectorLaneMap2 (vectorCmpLane .ge)
      (ngLanes pbytes off)
      (List.replicate 16 (.scalar (.int false 8 0x30))) =
      some ((List.range 16).map fun j =>
        .scalar (.bool (decide (0x30 ≤ (pbytes (off + j)).toNat)))) := by
    simpa [ngLanes] using
      vectorLaneMap2_ge_u8 16 (fun j => (pbytes (off + j)).toNat) 0x30
  have hge : evalBin .ge (.vector Ty.u8 (ngLanes pbytes off))
      (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 0x30)))) =
      .ok (.vector .bool
        ((List.range 16).map fun j =>
          .scalar (.bool (decide (0x30 ≤ (pbytes (off + j)).toNat))))) :=
    evalBin_vector_cmp .ge (Or.inr (Or.inr (Or.inr rfl)))
      Ty.u8 Ty.u8 (ngLanes pbytes off)
      (List.replicate 16 (.scalar (.int false 8 0x30)))
      ((List.range 16).map fun j =>
        .scalar (.bool (decide (0x30 ≤ (pbytes (off + j)).toNat))))
      (ty_beq_self Ty.u8) hlen hmap
  have hege := evalNG_binop p st (.vector 16 .bool) .ge ngVLocal ngSplat0
    (.vector Ty.u8 (ngLanes pbytes off))
    (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 0x30))))
    (.vector .bool
      ((List.range 16).map fun j =>
        .scalar (.bool (decide (0x30 ≤ (pbytes (off + j)).toNat)))))
    st st hv hs hge
  have hbits : vectorBoolNat
      ((List.range 16).map fun j =>
        .scalar (.bool (decide (0x30 ≤ (pbytes (off + j)).toNat)))) =
      some (ngGeMask pbytes off) := by
    simpa [ngGeMask, ngBoolLanes] using
      vectorBoolNat_ngBoolLanes
        (fun j => decide (0x30 ≤ (pbytes (off + j)).toNat))
  have hcast := evalCast_bitCast_vector_bool 16
    ((List.range 16).map fun j =>
      .scalar (.bool (decide (0x30 ≤ (pbytes (off + j)).toNat))))
    (ngGeMask pbytes off) (by simp) hbits
  have hres := evalNG_cast p st .bitCast Ty.u16
    (.binop s100 (.vector 16 .bool) .ge ngVLocal ngSplat0)
    (.vector .bool
      ((List.range 16).map fun j =>
        .scalar (.bool (decide (0x30 ≤ (pbytes (off + j)).toNat)))))
    (.scalar (.int false 16 (ngGeMask pbytes off))) st hege hcast
  simpa [ngGeInit] using hres

private theorem evalNG_leInit (p : Program) (pbytes : Nat → UInt8)
    (n off : Nat) (st : State)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hbound : off + 16 ≤ n + 16)
    (h5 : Env.lookup st.env 5 =
      some ⟨5, .vector Ty.u8 (ngLanes pbytes off), .const⟩) :
    evalNGExpr p st ngLeInit =
      some (Val.scalar (SVal.int false 16 (ngLeMask pbytes off)), st) := by
  have hv : evalNGExpr p st ngVLocal =
      some (.vector Ty.u8 (ngLanes pbytes off), st) := by
    simpa [ngVLocal] using
      evalNG_local p st 5 (.vector 16 Ty.u8)
        ⟨5, .vector Ty.u8 (ngLanes pbytes off), .const⟩ h5
  have hs : evalNGExpr p st ngSplat9 =
      some (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 0x39))), st) := by
    simpa [ngSplat9] using evalNG_splatCast16 p st 0x39 (by decide)
  have hlen : (ngLanes pbytes off).length =
      (List.replicate 16 (Val.scalar (SVal.int false 8 0x39))).length := by
    simp [ngLanes]
  have hmap : vectorLaneMap2 (vectorCmpLane .le)
      (ngLanes pbytes off)
      (List.replicate 16 (.scalar (.int false 8 0x39))) =
      some ((List.range 16).map fun j =>
        .scalar (.bool (decide ((pbytes (off + j)).toNat ≤ 0x39)))) := by
    simpa [ngLanes] using
      vectorLaneMap2_le_u8 16 (fun j => (pbytes (off + j)).toNat) 0x39
  have hle : evalBin .le (.vector Ty.u8 (ngLanes pbytes off))
      (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 0x39)))) =
      .ok (.vector .bool
        ((List.range 16).map fun j =>
          .scalar (.bool (decide ((pbytes (off + j)).toNat ≤ 0x39))))) :=
    evalBin_vector_cmp .le (Or.inr (Or.inl rfl))
      Ty.u8 Ty.u8 (ngLanes pbytes off)
      (List.replicate 16 (.scalar (.int false 8 0x39)))
      ((List.range 16).map fun j =>
        .scalar (.bool (decide ((pbytes (off + j)).toNat ≤ 0x39))))
      (ty_beq_self Ty.u8) hlen hmap
  have hele := evalNG_binop p st (.vector 16 .bool) .le ngVLocal ngSplat9
    (.vector Ty.u8 (ngLanes pbytes off))
    (.vector Ty.u8 (List.replicate 16 (.scalar (.int false 8 0x39))))
    (.vector .bool
      ((List.range 16).map fun j =>
        .scalar (.bool (decide ((pbytes (off + j)).toNat ≤ 0x39)))))
    st st hv hs hle
  have hbits : vectorBoolNat
      ((List.range 16).map fun j =>
        .scalar (.bool (decide ((pbytes (off + j)).toNat ≤ 0x39)))) =
      some (ngLeMask pbytes off) := by
    simpa [ngLeMask, ngBoolLanes] using
      vectorBoolNat_ngBoolLanes
        (fun j => decide ((pbytes (off + j)).toNat ≤ 0x39))
  have hcast := evalCast_bitCast_vector_bool 16
    ((List.range 16).map fun j =>
      .scalar (.bool (decide ((pbytes (off + j)).toNat ≤ 0x39))))
    (ngLeMask pbytes off) (by simp) hbits
  have hres := evalNG_cast p st .bitCast Ty.u16
    (.binop s100 (.vector 16 .bool) .le ngVLocal ngSplat9)
    (.vector .bool
      ((List.range 16).map fun j =>
        .scalar (.bool (decide ((pbytes (off + j)).toNat ≤ 0x39)))))
    (.scalar (.int false 16 (ngLeMask pbytes off))) st hele hcast
  simpa [ngLeInit] using hres

private theorem evalNG_mInit (p : Program) (pbytes : Nat → UInt8)
    (n off : Nat) (st : State)
    (h6 : Env.lookup st.env 6 =
      some ⟨6, .scalar (.int false 16 (ngGeMask pbytes off)), .const⟩)
    (h7 : Env.lookup st.env 7 =
      some ⟨7, .scalar (.int false 16 (ngLeMask pbytes off)), .const⟩) :
    evalNGExpr p st ngMInit =
      some (Val.scalar (SVal.int false 16 (ngFastMask pbytes off)), st) := by
  have h6e : evalNGExpr p st ngGeLocal =
      some (.scalar (.int false 16 (ngGeMask pbytes off)), st) := by
    simpa [ngGeLocal] using
      evalNG_local p st 6 Ty.u16
        ⟨6, .scalar (.int false 16 (ngGeMask pbytes off)), .const⟩ h6
  have h7e : evalNGExpr p st ngLeLocal =
      some (.scalar (.int false 16 (ngLeMask pbytes off)), st) := by
    simpa [ngLeLocal] using
      evalNG_local p st 7 Ty.u16
        ⟨7, .scalar (.int false 16 (ngLeMask pbytes off)), .const⟩ h7
  have hand := evalNG_binop p st Ty.u16 .bitAnd ngGeLocal ngLeLocal
    (.scalar (.int false 16 (ngGeMask pbytes off)))
    (.scalar (.int false 16 (ngLeMask pbytes off)))
    (.scalar (.int false 16
      (ngGeMask pbytes off &&& ngLeMask pbytes off))) st st h6e h7e
    (evalBin_and_u16 (ngGeMask pbytes off) (ngLeMask pbytes off))
  have hmask : (ngGeMask pbytes off &&& ngLeMask pbytes off) =
      ngFastMask pbytes off := (ngFastMask_eq_and pbytes off).symm
  have hand' : evalNGExpr p st ngMInit =
      some (.scalar (.int false 16 (ngFastMask pbytes off)), st) := by
    rw [hmask] at hand
    simpa [ngMInit] using hand
  exact hand'

private theorem evalNG_ctz_u16 (p : Program) (st : State) (a : Expr)
    (va : Val) (st1 : State) (n : Nat)
    (ha : evalNGExpr p st a = some (va, st1))
    (hty : va.ty? = some (.int false 16))
    (hn : va.asNat? = some n) (hnz : n ≠ 0) (hlt : n < 2 ^ 16) :
    evalNGExpr p st (.builtin s100 Ty.u16 .ctz [a]) =
      some (.scalar (.int false 16 (ctzNatAux n 16)), st1) := by
  have hcztlt : ctzNatAux n 16 < 2 ^ 16 := by
    have h := ctzNatAux_le n 16
    omega
  have hof : Val.ofIntAt? (.int false 16) (ctzNatAux n 16) =
      some (.scalar (.int false 16 (ctzNatAux n 16))) := by
    simp [Val.ofIntAt?, SVal.ofIntAt?, hcztlt]
  have hcond :
      ((16 : Nat) == 16) && decide (0 < 16 ∧ 16 ≤ 64) = true := by
    decide
  simp [evalNGExpr, ha, hty, hn, hnz, hlt, hof, hcond]

private theorem evalNG_runInit (p : Program) (pbytes : Nat → UInt8)
    (n off : Nat) (st : State)
    (h8 : Env.lookup st.env 8 =
      some ⟨8, .scalar (.int false 16 (ngFastMask pbytes off)), .const⟩) :
    evalNGExpr p st ngRunInit =
      some (Val.scalar (SVal.int false 64 (ngFastRun pbytes off)), st) := by
  have h8e : evalNGExpr p st ngMLocal =
      some (.scalar (.int false 16 (ngFastMask pbytes off)), st) := by
    simpa [ngMLocal] using
      evalNG_local p st 8 Ty.u16
        ⟨8, .scalar (.int false 16 (ngFastMask pbytes off)), .const⟩ h8
  have hffff := evalNG_intLit_u16 p st 0xFFFF (by decide)
  have hcondExpr : evalNGExpr p st
      (.binop s100 .bool .eq ngMLocal (.intLit s100 Ty.u16 0xFFFF)) =
      some (.scalar (.bool (decide (ngFastMask pbytes off = 0xFFFF))), st) := by
    simpa using
      evalNG_binop p st .bool .eq ngMLocal (.intLit s100 Ty.u16 0xFFFF)
        (.scalar (.int false 16 (ngFastMask pbytes off)))
        (.scalar (.int false 16 0xFFFF))
        (.scalar (.bool (decide (ngFastMask pbytes off = 0xFFFF)))) st st
        h8e hffff (evalBin_eq_u16 (ngFastMask pbytes off) 0xFFFF)
  have h16 := evalNG_intLit_u64 p st 16 (by decide)
  by_cases hfull : ngFastMask pbytes off = 0xFFFF
  · have hcb : evalNGExpr p st
        (.binop s100 .bool .eq ngMLocal (.intLit s100 Ty.u16 0xFFFF)) =
        some (.scalar (.bool true), st) := by
      simpa [hfull] using hcondExpr
    have hif := evalNG_ifE_true p st Ty.u64
      (.binop s100 .bool .eq ngMLocal (.intLit s100 Ty.u16 0xFFFF))
      (.intLit s100 Ty.u64 16)
      (.cast s100 .ascribe Ty.u64
        (.builtin s100 Ty.u16 .ctz [ngCtzArg]))
      st (.scalar (.int false 64 16)) st hcb h16
    have hrun : ngFastRun pbytes off = 16 := by
      unfold ngFastRun
      rw [if_pos hfull]
    rw [hrun]
    simpa [ngRunInit] using hif
  · have hcb : evalNGExpr p st
        (.binop s100 .bool .eq ngMLocal (.intLit s100 Ty.u16 0xFFFF)) =
        some (.scalar (.bool false), st) := by
      simpa [hfull] using hcondExpr
    have hmasklt := ngFastMask_lt pbytes off
    have hneg : evalNGExpr p st (.unop s100 Ty.u16 .bitNot ngMLocal) =
        some (.scalar (.int false 16 (0xFFFF - ngFastMask pbytes off)), st) :=
      evalNG_unop p st Ty.u16 .bitNot ngMLocal
        (.scalar (.int false 16 (ngFastMask pbytes off)))
        (.scalar (.int false 16 (0xFFFF - ngFastMask pbytes off))) st h8e
        (evalUn_bitNot_u16 (ngFastMask pbytes off) hmasklt)
    have hand := evalNG_binop p st Ty.u16 .bitAnd
      (.unop s100 Ty.u16 .bitNot ngMLocal)
      (.intLit s100 Ty.u16 0xFFFF)
      (.scalar (.int false 16 (0xFFFF - ngFastMask pbytes off)))
      (.scalar (.int false 16 0xFFFF))
      (.scalar (.int false 16
        ((0xFFFF - ngFastMask pbytes off) &&& 0xFFFF))) st st hneg hffff
      (evalBin_and_u16 (0xFFFF - ngFastMask pbytes off) 0xFFFF)
    have handm : evalNGExpr p st ngCtzArg =
        some (.scalar (.int false 16
          (0xFFFF - ngFastMask pbytes off)), st) := by
      have heq : ((0xFFFF - ngFastMask pbytes off) &&& 0xFFFF) =
          0xFFFF - ngFastMask pbytes off :=
        nat_and_ffff_eq_self (0xFFFF - ngFastMask pbytes off)
          (ngMask_sub_lt pbytes off)
      rw [heq] at hand
      simpa [ngCtzArg] using hand
    have hctzval : evalNGExpr p st
        (.builtin s100 Ty.u16 .ctz [ngCtzArg]) =
        some (.scalar (.int false 16
          (ctzNatAux (0xFFFF - ngFastMask pbytes off) 16)), st) :=
      evalNG_ctz_u16 p st ngCtzArg
        (.scalar (.int false 16 (0xFFFF - ngFastMask pbytes off))) st
        (0xFFFF - ngFastMask pbytes off) handm rfl rfl
        (ngMask_sub_ne_zero_of_ne pbytes off hfull)
        (ngMask_sub_lt pbytes off)
    have hctzlt : ctzNatAux (0xFFFF - ngFastMask pbytes off) 16 < 2 ^ 64 := by
      have h := ctzNatAux_le (0xFFFF - ngFastMask pbytes off) 16
      omega
    have hasc : evalNGExpr p st
        (.cast s100 .ascribe Ty.u64
          (.builtin s100 Ty.u16 .ctz [ngCtzArg])) =
        some (.scalar (.int false 64
          (ctzNatAux (0xFFFF - ngFastMask pbytes off) 16)), st) :=
      evalNG_cast p st .ascribe Ty.u64
        (.builtin s100 Ty.u16 .ctz [ngCtzArg])
        (.scalar (.int false 16
          (ctzNatAux (0xFFFF - ngFastMask pbytes off) 16)))
        (.scalar (.int false 64
          (ctzNatAux (0xFFFF - ngFastMask pbytes off) 16))) st
        hctzval (evalCast_ascribe_i16_u64 _ hctzlt)
    have hif := evalNG_ifE_false p st Ty.u64
      (.binop s100 .bool .eq ngMLocal (.intLit s100 Ty.u16 0xFFFF))
      (.intLit s100 Ty.u64 16)
      (.cast s100 .ascribe Ty.u64
        (.builtin s100 Ty.u16 .ctz [ngCtzArg]))
      st (.scalar (.int false 64
        (ctzNatAux (0xFFFF - ngFastMask pbytes off) 16))) st hcb hasc
    have hrun : ngFastRun pbytes off =
        ctzNatAux (0xFFFF - ngFastMask pbytes off) 16 := by
      unfold ngFastRun
      rw [if_neg hfull]
    rw [hrun]
    simpa [ngRunInit] using hif

macro "ng_depth" : tactic =>
  `(tactic| (simp [ngExprDepth, ngCond2, ngCond3, ngCond4, ngCondInner,
    ngCond6, ngCond7, ngCond8, ngCondB, ngCondLoop, ngCond9, ngCond10,
    ngCondF, ngCond11, ngCondD, ngP, ngN, ngErrp, ngI, ngAtLocal,
    ngVLocal, ngGeLocal, ngLeLocal, ngMLocal, ngRunLocal, ngPAtI,
    ngAtInit, ngVInit, ngSplat0, ngSplat9, ngGeInit, ngLeInit,
    ngMInit, ngCtzArg, ngRunInit]) <;> try omega)

private theorem runNG_cond2 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩) :
    runTask p o fuel (.expr st ngCond2) =
      .ev (.ok (.scalar (.bool
        (decide (0 < n) && decide ((pbytes 0).toNat = 0x2D)))) st) :=
  runTask_expr_eval' p o fuel st ngCond2 _ _ (by
    have hd : ngExprDepth ngCond2 ≤ 20 := by ng_depth
    omega) (evalNG_cond2 p pbytes n st hheap h0 h1)

private theorem runNG_cond3 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi1 : i + 1 < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond3) =
      .ev (.ok (.scalar (.bool
        ((decide (i < n) && decide ((pbytes i).toNat = 0x30)) &&
          decide (i + 1 = n)))) st) :=
  runTask_expr_eval' p o fuel st ngCond3 _ _ (by
    have hd : ngExprDepth ngCond3 ≤ 20 := by ng_depth
    omega) (evalNG_cond3 p pbytes n i st hheap hin hi1 h0 h1 h3)

private theorem runNG_cond4 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond4) =
      .ev (.ok (.scalar (.bool
        ((decide (i < n) && decide (0x31 ≤ (pbytes i).toNat)) &&
          decide ((pbytes i).toNat ≤ 0x39)))) st) :=
  runTask_expr_eval' p o fuel st ngCond4 _ _ (by
    have hd : ngExprDepth ngCond4 ≤ 20 := by ng_depth
    omega) (evalNG_cond4 p pbytes n i st hheap hin hi64 h0 h1 h3)

private theorem runNG_condInner (p : Program) (o : ExternOracle)
    (fuel : Nat) (n i r : Nat) (st : State)
    (hfuel : 20 ≤ fuel) (hi64 : i < 2 ^ 64) (hr64 : r < 2 ^ 64)
    (hsafe : i + r < 2 ^ 64)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩)
    (h9 : Env.lookup st.env 9 =
      some ⟨9, .scalar (.int false 64 r), .const⟩) :
    runTask p o fuel (.expr st ngCondInner) =
      .ev (.ok (.scalar (.bool (decide (i + r = n)))) st) :=
  runTask_expr_eval' p o fuel st ngCondInner _ _ (by
    have hd : ngExprDepth ngCondInner ≤ 20 := by ng_depth
    omega) (evalNG_condInner p n i r st hi64 hr64 hsafe h1 h3 h9)

private theorem runNG_cond6 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond6) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) && decide ((pbytes i).toNat = 0x2D)))) st) :=
  runTask_expr_eval' p o fuel st ngCond6 _ _ (by
    have hd : ngExprDepth ngCond6 ≤ 20 := by ng_depth
    omega) (evalNG_cond6 p pbytes n i st hheap hin hi64 h0 h1 h3)

private theorem runNG_cond7 (p : Program) (o : ExternOracle)
    (fuel : Nat) (n i : Nat) (st : State) (hfuel : 20 ≤ fuel)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond7) =
      .ev (.ok (.scalar (.bool (decide (n ≤ i)))) st) :=
  runTask_expr_eval' p o fuel st ngCond7 _ _ (by
    have hd : ngExprDepth ngCond7 ≤ 20 := by ng_depth
    omega) (evalNG_cond7 p n i st h1 h3)

private theorem runNG_cond8 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond8) =
      .ev (.ok (.scalar (.bool
        (decide ((pbytes i).toNat = 0x30)))) st) :=
  runTask_expr_eval' p o fuel st ngCond8 _ _ (by
    have hd : ngExprDepth ngCond8 ≤ 20 := by ng_depth
    omega) (evalNG_cond8 p pbytes n i st hheap hin hi64 h0 h3)

private theorem runNG_condB (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCondB) =
      .ev (.ok (.scalar (.bool
        (decide (0x31 ≤ (pbytes i).toNat) &&
          decide ((pbytes i).toNat ≤ 0x39)))) st) :=
  runTask_expr_eval' p o fuel st ngCondB _ _ (by
    have hd : ngExprDepth ngCondB ≤ 20 := by ng_depth
    omega) (evalNG_condB p pbytes n i st hheap hin hi64 h0 h3)

private theorem runNG_condLoop (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCondLoop) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) && ngIsDigit (pbytes i)))) st) :=
  runTask_expr_eval' p o fuel st ngCondLoop _ _ (by
    have hd : ngExprDepth ngCondLoop ≤ 20 := by ng_depth
    omega) (evalNG_condLoop p pbytes n i st hheap hin hi64 h0 h1 h3)

private theorem runNG_cond9 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond9) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) && decide ((pbytes i).toNat = 0x2E)))) st) :=
  runTask_expr_eval' p o fuel st ngCond9 _ _ (by
    have hd : ngExprDepth ngCond9 ≤ 20 := by ng_depth
    omega) (evalNG_cond9 p pbytes n i st hheap hin hi64 h0 h1 h3)

private theorem runNG_cond10 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond10) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) &&
          (decide ((pbytes i).toNat = 0x65) ||
            decide ((pbytes i).toNat = 0x45))))) st) :=
  runTask_expr_eval' p o fuel st ngCond10 _ _ (by
    have hd : ngExprDepth ngCond10 ≤ 20 := by ng_depth
    omega) (evalNG_cond10 p pbytes n i st hheap hin hi64 h0 h1 h3)

private theorem runNG_condF (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCondF) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) &&
          (decide ((pbytes i).toNat = 0x2B) ||
            decide ((pbytes i).toNat = 0x2D))))) st) :=
  runTask_expr_eval' p o fuel st ngCondF _ _ (by
    have hd : ngExprDepth ngCondF ≤ 20 := by ng_depth
    omega) (evalNG_condF p pbytes n i st hheap hin hi64 h0 h1 h3)

private theorem runNG_cond11 (p : Program) (o : ExternOracle)
    (fuel : Nat) (n i : Nat) (st : State) (hfuel : 20 ≤ fuel)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCond11) =
      .ev (.ok (.scalar (.bool (decide (i ≠ n)))) st) :=
  runTask_expr_eval' p o fuel st ngCond11 _ _ (by
    have hd : ngExprDepth ngCond11 ≤ 20 := by ng_depth
    omega) (evalNG_cond11 p n i st h1 h3)

private theorem runNG_condD (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n i : Nat) (st : State)
    (hfuel : 20 ≤ fuel)
    (hheap : st.heap = numGrammarStartHeap pbytes n)
    (hin : i ≤ n) (hi64 : i < 2 ^ 64)
    (h0 : Env.lookup st.env 0 = some ⟨0, ngPVal, .const⟩)
    (h1 : Env.lookup st.env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup st.env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩) :
    runTask p o fuel (.expr st ngCondD) =
      .ev (.ok (.scalar (.bool
        ((decide (n ≤ i) || decide ((pbytes i).toNat < 0x30)) ||
          decide (0x39 < (pbytes i).toNat)))) st) := by
  exact runTask_expr_eval' p o fuel st ngCondD _ _ (by
    have hd : ngExprDepth ngCondD ≤ 20 := by ng_depth
    omega) (evalNG_condD p pbytes n i st hheap hin hi64 h0 h1 h3)
private theorem runAssignInc (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 20 ≤ fuel) (hExtra : ngExtraOk extra)
    (hi : i + 1 < 2 ^ 64) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngAssignInc) =
      .ex (.normal (ngState pbytes n extra (i + 1))) := by
  let st := ngState pbytes n extra i
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 19 ≤ F := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hil : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have h1lit := evalNG_intLit_u64 p st 1 (by decide)
  have hrhsEval : evalNGExpr p st
      (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1)) =
      some (.scalar (.int false 64 (i + 1)), st) :=
    evalNG_binop p st Ty.u64 .add ngI (.intLit s100 Ty.u64 1)
      (.scalar (.int false 64 i)) (.scalar (.int false 64 1))
      (.scalar (.int false 64 (i + 1))) st st hil h1lit
      (evalBin_add_u64 i 1 hi)
  have hrhs : runTask p o F (.expr st
      (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1))) =
      .ev (.ok (.scalar (.int false 64 (i + 1))) st) :=
    runTask_expr_eval' p o F st
      (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1))
      (.scalar (.int false 64 (i + 1))) st (by
        have hd : ngExprDepth
            (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1)) ≤ 10 := by ng_depth
        omega) hrhsEval
  have hassign : Env.assign? st.env 3
      (.scalar (.int false 64 (i + 1))) = .ok (ngEnv n extra (i + 1)) := by
    simpa [st, ngState] using ngEnv_assign n extra i (i + 1) hExtra
  have hass := runTask_stmt_assign p o F st s100 3
    (.binop s100 Ty.u64 .add ngI (.intLit s100 Ty.u64 1))
    (.scalar (.int false 64 (i + 1))) st (ngEnv n extra (i + 1))
    hrhs hassign
  simpa [ngAssignInc, st, ngState] using hass

private theorem runIncI (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 22 ≤ fuel) (hExtra : ngExtraOk extra)
    (hi : i + 1 < 2 ^ 64) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngIncI) =
      .ex (.normal (ngState pbytes n extra (i + 1))) := by
  obtain ⟨S, rfl⟩ : ∃ S, fuel = S + 1 := ⟨fuel - 1, by omega⟩
  have hS : 21 ≤ S := by omega
  have hass := runAssignInc p o S pbytes n extra i (by omega) hExtra hi
  have hsk := runSkip p o S (ngState pbytes n extra (i + 1)) (by omega)
  have hseq := runTask_stmt_seq p o S (ngState pbytes n extra i) s100
    ngAssignInc ngSkip (ngState pbytes n extra (i + 1))
    (.ex (.normal (ngState pbytes n extra (i + 1)))) hass hsk
  simpa [ngIncI] using hseq

private theorem runStoreI (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 20 ≤ fuel) (hExtra : ngExtraOk extra)
    (hi64 : i < 2 ^ 64) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngStoreI) =
      .ex (.normal
        { ngState pbytes n extra i with
          heap := numGrammarErrpHeapWith pbytes n i }) := by
  let st := ngState pbytes n extra i
  let st' : State := { st with heap := numGrammarErrpHeapWith pbytes n i }
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 19 ≤ F := by omega
  have h2 := ngState_lookup2 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hbaseE : evalNGExpr p st ngErrp =
      some (.singlePtr numGrammarErrpPtr Ty.u64, st) := by
    simpa [ngErrp, numGrammarErrpVal, numGrammarErrpPtr] using
      evalNG_local p st 2 (.ptr false Ty.u64)
        ⟨2, numGrammarErrpVal, .const⟩ h2
  have hbase : runTask p o F (.expr st ngErrp) =
      .ev (.ok (.singlePtr numGrammarErrpPtr Ty.u64) st) :=
    runTask_expr_eval' p o F st ngErrp _ _ (by
      have hd : ngExprDepth ngErrp ≤ 10 := by ng_depth
      omega) hbaseE
  have hidxE : evalNGExpr p st (.intLit s100 Ty.usize 0) =
      some (.scalar (.int false 64 0), st) :=
    evalNG_intLit_usize p st 0 (by decide)
  have hidx : runTask p o F (.expr st (.intLit s100 Ty.usize 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st) :=
    runTask_expr_eval' p o F st (.intLit s100 Ty.usize 0) _ _ (by
      have hd : ngExprDepth (.intLit s100 Ty.usize 0) ≤ 10 := by ng_depth
      omega) hidxE
  have hrhsE : evalNGExpr p st ngI =
      some (.scalar (.int false 64 i), st) := by
    simpa [ngI] using
      evalNG_local p st 3 Ty.u64 ⟨3, .scalar (.int false 64 i), .var⟩ h3
  have hrhs : runTask p o F (.expr st ngI) =
      .ev (.ok (.scalar (.int false 64 i)) st) :=
    runTask_expr_eval' p o F st ngI _ _ (by
      have hd : ngExprDepth ngI ≤ 10 := by ng_depth
      omega) hrhsE
  have hvi : (Val.scalar (.int false 64 0)).asNat? = some 0 := rfl
  have hwrite : PtrOps.writeVal? numGrammarErrpPtr Ty.u64 st.heap 0
      (.scalar (.int false 64 i)) =
      .ok (numGrammarErrpHeapWith pbytes n i) := by
    simpa [st, ngState] using ngErrp_write pbytes n i hi64
  have hstore := runTask_stmt_store_ptr p o F st s100 ngErrp
    (.intLit s100 Ty.usize 0) ngI numGrammarErrpPtr Ty.u64 st
    (.scalar (.int false 64 0)) st (.scalar (.int false 64 i)) st
    (numGrammarErrpHeapWith pbytes n i) hbase hidx hvi hrhs hwrite
  simpa [ngStoreI, st, st'] using hstore

private theorem runStoreRetFalse (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 30 ≤ fuel) (hExtra : ngExtraOk extra)
    (hi64 : i < 2 ^ 64) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngStoreRetFalse) =
      .ex (.returned (.scalar (.bool false))
        { ngState pbytes n extra i with
          heap := numGrammarErrpHeapWith pbytes n i }) := by
  let st := ngState pbytes n extra i
  let st' : State := { st with heap := numGrammarErrpHeapWith pbytes n i }
  obtain ⟨S, rfl⟩ : ∃ S, fuel = S + 1 := ⟨fuel - 1, by omega⟩
  have hS : 29 ≤ S := by omega
  have hstore := runStoreI p o S pbytes n extra i (by omega) hExtra hi64
  have hstore' : runTask p o S (.stmt st ngStoreI) = .ex (.normal st') := by
    simpa [st, st'] using hstore
  have hret := runRetFalse p o S st' (by omega)
  have hseq := runTask_stmt_seq p o S st s100 ngStoreI ngRetFalse st'
    (.ex (.returned (.scalar (.bool false)) st')) hstore' hret
  simpa [ngStoreRetFalse, st, st'] using hseq

private theorem byte_fail_bool (b : UInt8) :
    (decide (b.toNat < 0x30) || decide (0x39 < b.toNat)) =
      ! ngIsDigit b := by
  unfold ngIsDigit
  rw [decide_and_bool (0x30 ≤ b.toNat) (b.toNat ≤ 0x39)]
  by_cases h1 : b.toNat < 0x30
  · have hnot : ¬ 0x30 ≤ b.toNat := by omega
    have hd1 : decide (b.toNat < 0x30) = true := decide_eq_true h1
    have hd2 : decide (0x30 ≤ b.toNat) = false := decide_eq_false hnot
    simp [hd1, hd2]
  · by_cases h2 : 0x39 < b.toNat
    · have hnot : ¬ b.toNat ≤ 0x39 := by omega
      have hd1 : decide (b.toNat < 0x30) = false := decide_eq_false h1
      have hd2 : decide (0x39 < b.toNat) = true := decide_eq_true h2
      have hd3 : decide (b.toNat ≤ 0x39) = false := decide_eq_false hnot
      simp [hd1, hd2, hd3]
    · have hge : 0x30 ≤ b.toNat := by omega
      have hle : b.toNat ≤ 0x39 := by omega
      have hd1 : decide (b.toNat < 0x30) = false := decide_eq_false h1
      have hd2 : decide (0x39 < b.toNat) = false := decide_eq_false h2
      have hd3 : decide (0x30 ≤ b.toNat) = true := decide_eq_true hge
      have hd4 : decide (b.toNat ≤ 0x39) = true := decide_eq_true hle
      simp [hd1, hd2, hd3, hd4]

private theorem condD_eq_fail (n i : Nat) (b : UInt8) :
    ((decide (n ≤ i) || decide (b.toNat < 0x30)) ||
        decide (0x39 < b.toNat)) =
      (decide (n ≤ i) || ! ngIsDigit b) := by
  rw [Bool.or_assoc, byte_fail_bool b]

private theorem runDigitLoop (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) :
    ∀ (k i fuel : Nat), i + k = n → 100 + k ≤ fuel →
      runTask p o fuel
          (.loop (ngState pbytes n extra i) ngCondLoop none ngIncI) =
        .ex (.normal
          (ngState pbytes n extra (ngDigitScanAux pbytes n k i))) := by
  intro k
  induction k with
  | zero =>
      intro i fuel hik hfuel
      let st := ngState pbytes n extra i
      have hieq : i = n := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hF : 6 ≤ F := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have h0 := ngState_lookup0 pbytes n extra i hExtra
      have h1 := ngState_lookup1 pbytes n extra i hExtra
      have h3 := ngState_lookup3 pbytes n extra i hExtra
      have hcond := runNG_condLoop p o F pbytes n i st (by omega) (by rfl)
        (by omega) hi64 h0 h1 h3
      have hnot : ¬ i < n := by omega
      have hdec : decide (i < n) = false := decide_eq_false hnot
      have hcondF : runTask p o F (.expr st ngCondLoop) =
          .ev (.ok (.scalar (.bool false)) st) := by
        have hc := hcond
        simp [hdec] at hc
        exact hc
      have hstep := runTask_loop_false p o F st ngCondLoop ngIncI hcondF
      have hscan : ngDigitScanAux pbytes n 0 i = i := rfl
      simpa [st, hscan] using hstep
  | succ k ih =>
      intro i fuel hik hfuel
      let st := ngState pbytes n extra i
      have hilt : i < n := by omega
      have hi64 : i < 2 ^ 64 := by omega
      have hi1 : i + 1 < 2 ^ 64 := by omega
      obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
      have hFlo : 100 + k ≤ F := by omega
      have hF : 20 ≤ F := by omega
      have h0 := ngState_lookup0 pbytes n extra i hExtra
      have h1 := ngState_lookup1 pbytes n extra i hExtra
      have h3 := ngState_lookup3 pbytes n extra i hExtra
      have hcond := runNG_condLoop p o F pbytes n i st (by omega) (by rfl)
        (by omega) hi64 h0 h1 h3
      have hdec : decide (i < n) = true := decide_eq_true hilt
      have hboolsimp : (decide (i < n) && ngIsDigit (pbytes i)) =
          ngIsDigit (pbytes i) := by simp [hdec]
      have hcond' := hcond
      rw [hboolsimp] at hcond'
      cases hdig : ngIsDigit (pbytes i) with
      | true =>
          have hcondT : runTask p o F (.expr st ngCondLoop) =
              .ev (.ok (.scalar (.bool true)) st) := by
            simpa [hdig] using hcond'
          have hbody := runIncI p o F pbytes n extra i (by omega) hExtra hi1
          have hstep := runTask_loop_normal p o F st ngCondLoop ngIncI
            (ngState pbytes n extra (i + 1)) hcondT hbody
          have hrec := ih (i + 1) F (by omega) hFlo
          have hscan : ngDigitScanAux pbytes n (k + 1) i =
              ngDigitScanAux pbytes n k (i + 1) := by
            simp [ngDigitScanAux, hdec, hdig]
          rw [hstep, hrec]
          simpa [st, hscan]
      | false =>
          have hcondF : runTask p o F (.expr st ngCondLoop) =
              .ev (.ok (.scalar (.bool false)) st) := by
            simpa [hdig] using hcond'
          have hstep := runTask_loop_false p o F st ngCondLoop ngIncI hcondF
          have hscan : ngDigitScanAux pbytes n (k + 1) i = i := by
            simp [ngDigitScanAux, hdec, hdig]
          simpa [st, hscan] using hstep

private theorem ngDigitScanAux_bounds (pbytes : Nat → UInt8) (n : Nat) :
    ∀ (k i : Nat), i ≤ n →
      i ≤ ngDigitScanAux pbytes n k i ∧ ngDigitScanAux pbytes n k i ≤ n := by
  intro k
  induction k with
  | zero =>
      intro i hi
      exact ⟨Nat.le_refl i, hi⟩
  | succ k ih =>
      intro i hi
      unfold ngDigitScanAux
      by_cases hcond : (decide (i < n) && ngIsDigit (pbytes i)) = true
      · have hd : decide (i < n) = true := by
          cases d : decide (i < n) <;> simp_all
        have hilt : i < n := of_decide_eq_true hd
        have hrec := ih (i + 1) (by omega)
        simp [hcond]
        exact ⟨by omega, hrec.2⟩
      · have hfalse : (decide (i < n) && ngIsDigit (pbytes i)) = false := by
          cases h : (decide (i < n) && ngIsDigit (pbytes i)) <;> simp_all
        simp [hfalse, hi]

private theorem ngDigitScan_bounds (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i ≤ n) :
    i ≤ ngDigitScan pbytes n i ∧ ngDigitScan pbytes n i ≤ n :=
  ngDigitScanAux_bounds pbytes n (n - i) i hi

private theorem ngExpI2_le (pbytes : Nat → UInt8) (n i : Nat)
    (hi : i < n) : ngExpI2 pbytes n i ≤ n := by
  unfold ngExpI2 ngExpI1
  by_cases hsign :
      (decide (i + 1 < n) && ngIsSign (pbytes (i + 1))) = true
  · have hd : decide (i + 1 < n) = true := by
      cases d : decide (i + 1 < n) <;> simp_all
    have hilt : i + 1 < n := of_decide_eq_true hd
    simp [hsign]
    omega
  · have hfalse :
        (decide (i + 1 < n) && ngIsSign (pbytes (i + 1))) = false := by
      cases h : (decide (i + 1 < n) && ngIsSign (pbytes (i + 1))) <;>
        simp_all
    simp [hfalse]
    omega

private theorem runWhileLoopStmt (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 150 + (n - i) ≤ fuel) (hExtra : ngExtraOk extra)
    (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngWhileLoopStmt) =
      .ex (.normal (ngState pbytes n extra (ngDigitScan pbytes n i))) := by
  obtain ⟨S, rfl⟩ : ∃ S, fuel = S + 1 := ⟨fuel - 1, by omega⟩
  have hS : 149 + (n - i) ≤ S := by omega
  obtain ⟨K, rfl⟩ : ∃ K, S = K + 1 := ⟨S - 1, by omega⟩
  have hK : 148 + (n - i) ≤ K := by omega
  have hloop := runDigitLoop p o pbytes n extra hExtra hbound
    (n - i) i K (by omega) (by omega)
  have hwstmt : runTask p o (K + 1)
      (.stmt (ngState pbytes n extra i)
        (.while s100 ngCondLoop none ngIncI)) =
      runTask p o K
        (.loop (ngState pbytes n extra i) ngCondLoop none ngIncI) :=
    runTask_stmt_while p o K (ngState pbytes n extra i) s100 ngCondLoop
      none ngIncI
  have hloop' : runTask p o K
      (.loop (ngState pbytes n extra i) ngCondLoop none ngIncI) =
      .ex (.normal
        (ngState pbytes n extra (ngDigitScan pbytes n i))) := by
    have hd : ngDigitScan pbytes n i = ngDigitScanAux pbytes n (n - i) i := rfl
    simpa [hd] using hloop
  have hw : runTask p o (K + 1)
      (.stmt (ngState pbytes n extra i)
        (.while s100 ngCondLoop none ngIncI)) =
      .ex (.normal
        (ngState pbytes n extra (ngDigitScan pbytes n i))) :=
    hwstmt.trans hloop'
  have hsk := runSkip p o (K + 1)
    (ngState pbytes n extra (ngDigitScan pbytes n i)) (by omega)
  have hseq := runTask_stmt_seq p o (K + 1) (ngState pbytes n extra i) s100
    (.while s100 ngCondLoop none ngIncI) ngSkip
    (ngState pbytes n extra (ngDigitScan pbytes n i))
    (.ex (.normal (ngState pbytes n extra (ngDigitScan pbytes n i)))) hw hsk
  simpa [ngWhileLoopStmt] using hseq

private abbrev ngOutcomeState (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (r : Bool × Option Nat) : State :=
  match r.2 with
  | none => ngState pbytes n extra n
  | some w =>
      { ngState pbytes n extra w with
        heap := numGrammarErrpHeapWith pbytes n w }

private abbrev ngOutcome (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (r : Bool × Option Nat) : TaskRes :=
  .ex (.returned (.scalar (.bool r.1)) (ngOutcomeState pbytes n extra r))

private def ngAccepts (pbytes : Nat → UInt8) (n : Nat) (r : Bool × Option Nat)
    (res : TaskRes) : Prop :=
  ∃ st', res = .ex (.returned (.scalar (.bool r.1)) st') ∧
    st'.defers = [] ∧ st'.nextAlloc = 0 ∧
    st'.heap = match r.2 with
      | none => numGrammarStartHeap pbytes n
      | some w => numGrammarErrpHeapWith pbytes n w

private theorem ngOutcome_accepts (pbytes : Nat → UInt8) (n : Nat)
    (extra : Env) (r : Bool × Option Nat) :
    ngAccepts pbytes n r (ngOutcome pbytes n extra r) := by
  refine ⟨ngOutcomeState pbytes n extra r, rfl, ?_, ?_, ?_⟩
  · rcases r with ⟨b, o⟩
    cases o <;> simp [ngOutcomeState, ngState]
  · rcases r with ⟨b, o⟩
    cases o <;> simp [ngOutcomeState, ngState]
  · rcases r with ⟨b, o⟩
    cases o <;> simp [ngOutcomeState, ngState]

private theorem ngIsExp_eq (b : UInt8) :
    ngIsExp b =
      (decide (b.toNat = 0x65) || decide (b.toNat = 0x45)) := by
  unfold ngIsExp
  exact decide_or_bool (b.toNat = 0x65) (b.toNat = 0x45)

private theorem runInnerDStmt (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 200 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngInnerDStmt) =
      if ngFail pbytes n i then
        .ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra i with
            heap := numGrammarErrpHeapWith pbytes n i })
      else
        .ex (.normal (ngState pbytes n extra (ngDigitScan pbytes n i))) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 198 + (n - i) ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond := runNG_condD p o T pbytes n i st (by omega) (by rfl)
    hin hi64 h0 h1 h3
  have hcond' : runTask p o T (.expr st ngCondD) =
      .ev (.ok (.scalar (.bool (ngFail pbytes n i))) st) := by
    have hc := hcond
    unfold ngFail
    rw [condD_eq_fail n i (pbytes i)] at hc
    exact hc
  cases hfail : ngFail pbytes n i with
  | true =>
      have hcondT : runTask p o T (.expr st ngCondD) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [hfail] using hcond'
      have hstore := runStoreRetFalse p o T pbytes n extra i
        (by omega) hExtra hi64
      have hite := runTask_stmt_ite_true p o T st s100 ngCondD
        ngStoreRetFalse ngSkip
        (.ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra i with
            heap := numGrammarErrpHeapWith pbytes n i }))
        hcondT hstore
      have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
        (.ite s100 ngCondD ngStoreRetFalse ngSkip) ngWhileLoopStmt
        (.scalar (.bool false))
        ({ ngState pbytes n extra i with
          heap := numGrammarErrpHeapWith pbytes n i }) hite
      simpa [ngInnerDStmt, st, hfail] using hseq
  | false =>
      have hcondF : runTask p o T (.expr st ngCondD) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [hfail] using hcond'
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCondD
        ngStoreRetFalse ngSkip (.ex (.normal st)) hcondF hskip
      have hwhile := runWhileLoopStmt p o (T + 1) pbytes n extra i
        (by omega) hExtra hbound hin
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCondD ngStoreRetFalse ngSkip) ngWhileLoopStmt st
        (.ex (.normal (ngState pbytes n extra (ngDigitScan pbytes n i))))
        hite hwhile
      simpa [ngInnerDStmt, st, hfail] using hseq

private theorem runBody11 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 50 ≤ fuel) (hExtra : ngExtraOk extra)
    (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody11) =
      if i = n then
        .ex (.returned (.scalar (.bool true)) (ngState pbytes n extra i))
      else
        .ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra i with
            heap := numGrammarErrpHeapWith pbytes n i }) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 48 ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond := runNG_cond11 p o T n i st (by omega) h1 h3
  by_cases hi : i = n
  · have hdec : decide (i ≠ n) = false := by simp [hi]
    have hcondF : runTask p o T (.expr st ngCond11) =
        .ev (.ok (.scalar (.bool false)) st) := by
      have hc := hcond
      simp [hdec] at hc
      exact hc
    have hskip := runSkip p o T st (by omega)
    have hite := runTask_stmt_ite_false p o T st s100 ngCond11
      ngStoreRetFalse ngSkip (.ex (.normal st)) hcondF hskip
    have hret := runRetTrue p o (T + 1) st (by omega)
    have hseq := runTask_stmt_seq p o (T + 1) st s100
      (.ite s100 ngCond11 ngStoreRetFalse ngSkip) ngRetTrue st
      (.ex (.returned (.scalar (.bool true)) st)) hite hret
    simpa [ngBody11, st, hi] using hseq
  · have hdec : decide (i ≠ n) = true := decide_eq_true hi
    have hcondT : runTask p o T (.expr st ngCond11) =
        .ev (.ok (.scalar (.bool true)) st) := by
      have hc := hcond
      simp [hdec] at hc
      exact hc
    have hstore := runStoreRetFalse p o T pbytes n extra i
      (by omega) hExtra hi64
    have hite := runTask_stmt_ite_true p o T st s100 ngCond11
      ngStoreRetFalse ngSkip
      (.ex (.returned (.scalar (.bool false))
        { ngState pbytes n extra i with
          heap := numGrammarErrpHeapWith pbytes n i })) hcondT hstore
    have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
      (.ite s100 ngCond11 ngStoreRetFalse ngSkip) ngRetTrue
      (.scalar (.bool false))
      ({ ngState pbytes n extra i with
        heap := numGrammarErrpHeapWith pbytes n i }) hite
    simpa [ngBody11, st, hi] using hseq

private theorem runBody11_ng (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 50 ≤ fuel) (hExtra : ngExtraOk extra)
    (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody11) =
      ngOutcome pbytes n extra (ngFinal pbytes n i) := by
  have h := runBody11 p o fuel pbytes n extra i hfuel hExtra hbound hin
  by_cases hi : i = n
  · simp [hi, ngFinal, ngOutcome, ngOutcomeState] at h ⊢
    simpa [hi] using h
  · simp [hi, ngFinal, ngOutcome, ngOutcomeState] at h ⊢
    simpa [hi] using h
private theorem runBlock10 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 250 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n)
    (hilt : i < n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBlock10) =
      if ngFail pbytes n (ngExpI2 pbytes n i) then
        .ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra (ngExpI2 pbytes n i) with
            heap := numGrammarErrpHeapWith pbytes n (ngExpI2 pbytes n i) })
      else
        .ex (.normal (ngState pbytes n extra
          (ngDigitScan pbytes n (ngExpI2 pbytes n i)))) := by
  let st := ngState pbytes n extra i
  let st1 := ngState pbytes n extra (i + 1)
  obtain ⟨W, rfl⟩ : ∃ W, fuel = W + 3 := ⟨fuel - 3, by omega⟩
  have hW : 245 + (n - i) ≤ W := by omega
  have hi1lt : i + 1 ≤ n := by omega
  have hi1_64 : i + 1 < 2 ^ 64 := by omega
  have hass := runAssignInc p o (W + 2) pbytes n extra i
    (by omega) hExtra hi1_64
  have h0 := ngState_lookup0 pbytes n extra (i + 1) hExtra
  have h1 := ngState_lookup1 pbytes n extra (i + 1) hExtra
  have h3 := ngState_lookup3 pbytes n extra (i + 1) hExtra
  have hcondF := runNG_condF p o W pbytes n (i + 1) st1 (by omega)
    (by rfl) hi1lt hi1_64 h0 h1 h3
  cases hsign :
      (decide (i + 1 < n) && ngIsSign (pbytes (i + 1))) with
  | true =>
      have hsignDec : (decide (i + 1 < n) &&
          (decide ((pbytes (i + 1)).toNat = 0x2B) ||
            decide ((pbytes (i + 1)).toNat = 0x2D))) = true := by
        simpa [ngIsSign, ngIsPlus, ngIsMinus] using hsign
      have hcondT : runTask p o W (.expr st1 ngCondF) =
          .ev (.ok (.scalar (.bool true)) st1) := by
        have hc := hcondF
        simpa [hsignDec] using hc
      have hd : decide (i + 1 < n) = true := by
        cases d : decide (i + 1 < n) <;> simp_all
      have hilt1 : i + 1 < n := of_decide_eq_true hd
      have hi2_64 : i + 1 + 1 < 2 ^ 64 := by omega
      have hinc := runIncI p o W pbytes n extra (i + 1)
        (by omega) hExtra hi2_64
      have hite : runTask p o (W + 1) (.stmt st1
          (.ite s100 ngCondF ngIncI ngSkip)) =
          .ex (.normal (ngState pbytes n extra (i + 1 + 1))) :=
        runTask_stmt_ite_true p o W st1 s100 ngCondF ngIncI ngSkip _
          hcondT hinc
      have hinner := runInnerDStmt p o (W + 1) pbytes n extra (i + 1 + 1)
        (by omega) hExtra hbound (by omega)
      have hrest := runTask_stmt_seq p o (W + 1) st1 s100
        (.ite s100 ngCondF ngIncI ngSkip) ngInnerDStmt
        (ngState pbytes n extra (i + 1 + 1)) _
        hite hinner
      have houter := runTask_stmt_seq p o (W + 2) st s100 ngAssignInc
        (.seq s100 (.ite s100 ngCondF ngIncI ngSkip) ngInnerDStmt)
        st1 _ hass hrest
      have hi2 : ngExpI2 pbytes n i = i + 1 + 1 := by
        unfold ngExpI2 ngExpI1
        simp [hsign]
      simpa [ngBlock10, hi2, st, st1] using houter
  | false =>
      have hsignFalse : (decide (i + 1 < n) &&
          (decide ((pbytes (i + 1)).toNat = 0x2B) ||
            decide ((pbytes (i + 1)).toNat = 0x2D))) = false := by
        simpa [ngIsSign, ngIsPlus, ngIsMinus] using hsign
      have hcondF' : runTask p o W (.expr st1 ngCondF) =
          .ev (.ok (.scalar (.bool false)) st1) := by
        have hc := hcondF
        simpa [hsignFalse] using hc
      have hskip := runSkip p o W st1 (by omega)
      have hite := runTask_stmt_ite_false p o W st1 s100 ngCondF
        ngIncI ngSkip (.ex (.normal st1)) hcondF' hskip
      have hi1_eq : ngExpI2 pbytes n i = i + 1 := by
        unfold ngExpI2 ngExpI1
        simp [hsign]
      have hinner := runInnerDStmt p o (W + 1) pbytes n extra (i + 1)
        (by omega) hExtra hbound hi1lt
      have hrest := runTask_stmt_seq p o (W + 1) st1 s100
        (.ite s100 ngCondF ngIncI ngSkip) ngInnerDStmt st1 _
        hite hinner
      have houter := runTask_stmt_seq p o (W + 2) st s100 ngAssignInc
        (.seq s100 (.ite s100 ngCondF ngIncI ngSkip) ngInnerDStmt)
        st1 _ hass hrest
      simpa [ngBlock10, hi1_eq, st, st1] using houter

private theorem runBody10 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 300 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody10) =
      ngOutcome pbytes n extra (ngExponent pbytes n i) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 298 + (n - i) ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond10 := runNG_cond10 p o T pbytes n i st (by omega) (by rfl)
    hin hi64 h0 h1 h3
  have hcond10' : runTask p o T (.expr st ngCond10) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) && ngIsExp (pbytes i)))) st) := by
    have hc := hcond10
    rw [← ngIsExp_eq (pbytes i)] at hc
    exact hc
  cases h10 : (decide (i < n) && ngIsExp (pbytes i)) with
  | false =>
      have hcondF : runTask p o T (.expr st ngCond10) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [h10] using hcond10'
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCond10
        ngBlock10 ngSkip (.ex (.normal st)) hcondF hskip
      have hbody11 := runBody11_ng p o (T + 1) pbytes n extra i
        (by omega) hExtra hbound hin
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond10 ngBlock10 ngSkip) ngBody11 st
        (ngOutcome pbytes n extra (ngFinal pbytes n i)) hite hbody11
      have hmodel : ngExponent pbytes n i = ngFinal pbytes n i := by
        unfold ngExponent
        simp [h10]
      rw [hmodel]
      simpa [ngBody10, st] using hseq
  | true =>
      have hcondT : runTask p o T (.expr st ngCond10) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [h10] using hcond10'
      have hd : decide (i < n) = true := by
        cases d : decide (i < n) <;> simp_all
      have hilt : i < n := of_decide_eq_true hd
      have hi2le := ngExpI2_le pbytes n i hilt
      have hblock := runBlock10 p o T pbytes n extra i (by omega)
        hExtra hbound hin hilt
      cases hfail2 : ngFail pbytes n (ngExpI2 pbytes n i) with
      | true =>
          have hblockT : runTask p o T (.stmt st ngBlock10) =
              .ex (.returned (.scalar (.bool false))
                { ngState pbytes n extra (ngExpI2 pbytes n i) with
                  heap := numGrammarErrpHeapWith pbytes n
                    (ngExpI2 pbytes n i) }) := by
            have hb := hblock
            simp [hfail2] at hb
            exact hb
          have hite := runTask_stmt_ite_true p o T st s100 ngCond10
            ngBlock10 ngSkip _
            hcondT hblockT
          have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
            (.ite s100 ngCond10 ngBlock10 ngSkip) ngBody11
            (.scalar (.bool false)) _ hite
          have hmodel : ngExponent pbytes n i =
              (false, some (ngExpI2 pbytes n i)) := by
            unfold ngExponent
            simp [h10, hfail2]
          rw [hmodel]
          simp [ngOutcome]
          simpa [ngBody10, st] using hseq
      | false =>
          have hblockN : runTask p o T (.stmt st ngBlock10) =
              .ex (.normal (ngState pbytes n extra
                (ngDigitScan pbytes n (ngExpI2 pbytes n i)))) := by
            have hb := hblock
            simp [hfail2] at hb
            exact hb
          have hite := runTask_stmt_ite_true p o T st s100 ngCond10
            ngBlock10 ngSkip _
            hcondT hblockN
          have hscanle := (ngDigitScan_bounds pbytes n
            (ngExpI2 pbytes n i) hi2le).2
          have hbody11 := runBody11_ng p o (T + 1) pbytes n extra
            (ngDigitScan pbytes n (ngExpI2 pbytes n i))
            (by omega) hExtra hbound hscanle
          have hseq := runTask_stmt_seq p o (T + 1) st s100
            (.ite s100 ngCond10 ngBlock10 ngSkip) ngBody11
            (ngState pbytes n extra
              (ngDigitScan pbytes n (ngExpI2 pbytes n i))) _
            hite hbody11
          have hmodel : ngExponent pbytes n i =
              ngFinal pbytes n (ngDigitScan pbytes n (ngExpI2 pbytes n i)) := by
            unfold ngExponent
            simp [h10, hfail2]
          rw [hmodel]
          simpa [ngBody10, st] using hseq

private theorem runBlock9 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 220 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n)
    (hilt : i < n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBlock9) =
      if ngFail pbytes n (i + 1) then
        .ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra (i + 1) with
            heap := numGrammarErrpHeapWith pbytes n (i + 1) })
      else
        .ex (.normal (ngState pbytes n extra
          (ngDigitScan pbytes n (i + 1)))) := by
  let st := ngState pbytes n extra i
  let st1 := ngState pbytes n extra (i + 1)
  obtain ⟨W, rfl⟩ : ∃ W, fuel = W + 2 := ⟨fuel - 2, by omega⟩
  have hW : 218 + (n - i) ≤ W := by omega
  have hi1_64 : i + 1 < 2 ^ 64 := by omega
  have hass := runAssignInc p o (W + 1) pbytes n extra i
    (by omega) hExtra hi1_64
  have hinner := runInnerDStmt p o (W + 1) pbytes n extra (i + 1)
    (by omega) hExtra hbound (by omega)
  have hseq := runTask_stmt_seq p o (W + 1) st s100 ngAssignInc
    ngInnerDStmt st1 _ hass hinner
  simpa [ngBlock9, st, st1] using hseq

private theorem runBody9 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 350 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody9) =
      ngOutcome pbytes n extra (ngAfterInt pbytes n i) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 348 + (n - i) ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond9 := runNG_cond9 p o T pbytes n i st (by omega) (by rfl)
    hin hi64 h0 h1 h3
  have hcond9' : runTask p o T (.expr st ngCond9) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) && ngIsDot (pbytes i)))) st) := hcond9
  cases h9 : (decide (i < n) && ngIsDot (pbytes i)) with
  | false =>
      have hcondF : runTask p o T (.expr st ngCond9) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [h9] using hcond9'
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCond9
        ngBlock9 ngSkip (.ex (.normal st)) hcondF hskip
      have hbody10 := runBody10 p o (T + 1) pbytes n extra i
        (by omega) hExtra hbound hin
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond9 ngBlock9 ngSkip) ngBody10 st
        (ngOutcome pbytes n extra (ngExponent pbytes n i)) hite hbody10
      have hmodel : ngAfterInt pbytes n i = ngExponent pbytes n i := by
        unfold ngAfterInt
        simp [h9]
      rw [hmodel]
      simpa [ngBody9, st] using hseq
  | true =>
      have hcondT : runTask p o T (.expr st ngCond9) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [h9] using hcond9'
      have hd : decide (i < n) = true := by
        cases d : decide (i < n) <;> simp_all
      have hilt : i < n := of_decide_eq_true hd
      have hblock := runBlock9 p o T pbytes n extra i (by omega)
        hExtra hbound hin hilt
      cases hfail1 : ngFail pbytes n (i + 1) with
      | true =>
          have hblockT : runTask p o T (.stmt st ngBlock9) =
              .ex (.returned (.scalar (.bool false))
                { ngState pbytes n extra (i + 1) with
                  heap := numGrammarErrpHeapWith pbytes n (i + 1) }) := by
            have hb := hblock
            simp [hfail1] at hb
            exact hb
          have hite := runTask_stmt_ite_true p o T st s100 ngCond9
            ngBlock9 ngSkip _ hcondT hblockT
          have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
            (.ite s100 ngCond9 ngBlock9 ngSkip) ngBody10
            (.scalar (.bool false)) _ hite
          have hmodel : ngAfterInt pbytes n i =
              (false, some (i + 1)) := by
            unfold ngAfterInt
            simp [h9, hfail1]
          rw [hmodel]
          simp only [ngOutcome]
          simpa [ngBody9, st] using hseq
      | false =>
          have hblockN : runTask p o T (.stmt st ngBlock9) =
              .ex (.normal (ngState pbytes n extra
                (ngDigitScan pbytes n (i + 1)))) := by
            have hb := hblock
            simp [hfail1] at hb
            exact hb
          have hite := runTask_stmt_ite_true p o T st s100 ngCond9
            ngBlock9 ngSkip _ hcondT hblockN
          have hscan := ngDigitScan_bounds pbytes n (i + 1) (by omega)
          have hbody10 := runBody10 p o (T + 1) pbytes n extra
            (ngDigitScan pbytes n (i + 1))
            (by omega) hExtra hbound hscan.2
          have hseq := runTask_stmt_seq p o (T + 1) st s100
            (.ite s100 ngCond9 ngBlock9 ngSkip) ngBody10
            (ngState pbytes n extra (ngDigitScan pbytes n (i + 1))) _
            hite hbody10
          have hmodel : ngAfterInt pbytes n i =
              ngExponent pbytes n (ngDigitScan pbytes n (i + 1)) := by
            unfold ngAfterInt
            simp [h9, hfail1]
          rw [hmodel]
          simpa [ngBody9, st] using hseq

private theorem ngIsNonzeroDigit_eq (b : UInt8) :
    ngIsNonzeroDigit b =
      (decide (0x31 ≤ b.toNat) && decide (b.toNat ≤ 0x39)) := by
  unfold ngIsNonzeroDigit
  exact decide_and_bool (0x31 ≤ b.toNat) (b.toNat ≤ 0x39)

private theorem ngIsZero_eq (b : UInt8) :
    ngIsZero b = decide (b.toNat = 0x30) := rfl

private theorem ngIsMinus_eq (b : UInt8) :
    ngIsMinus b = decide (b.toNat = 0x2D) := rfl

private theorem ngIsSign_eq (b : UInt8) :
    ngIsSign b =
      (decide (b.toNat = 0x2B) || decide (b.toNat = 0x2D)) := rfl

private theorem runInnerIfB (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 180 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n)
    (hilt : i < n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngInnerIfB) =
      if ngIsNonzeroDigit (pbytes i) then
        .ex (.normal (ngState pbytes n extra
          (ngDigitScan pbytes n i)))
      else
        .ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra i with
            heap := numGrammarErrpHeapWith pbytes n i }) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 178 + (n - i) ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcondB := runNG_condB p o T pbytes n i st (by omega) (by rfl)
    hin hi64 h0 h3
  have hcondB' : runTask p o T (.expr st ngCondB) =
      .ev (.ok (.scalar (.bool (ngIsNonzeroDigit (pbytes i)))) st) := by
    have hc := hcondB
    rw [← ngIsNonzeroDigit_eq] at hc
    exact hc
  cases hnz : ngIsNonzeroDigit (pbytes i) with
  | true =>
      have hcondT : runTask p o T (.expr st ngCondB) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [hnz] using hcondB'
      have hwhile := runWhileLoopStmt p o T pbytes n extra i
        (by omega) hExtra hbound hin
      have hite := runTask_stmt_ite_true p o T st s100 ngCondB
        ngWhileLoopStmt ngStoreRetFalse
        (.ex (.normal (ngState pbytes n extra (ngDigitScan pbytes n i))))
        hcondT hwhile
      have hsk := runSkip p o (T + 1)
        (ngState pbytes n extra (ngDigitScan pbytes n i)) (by omega)
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCondB ngWhileLoopStmt ngStoreRetFalse) ngSkip
        (ngState pbytes n extra (ngDigitScan pbytes n i))
        (.ex (.normal (ngState pbytes n extra (ngDigitScan pbytes n i))))
        hite hsk
      simpa [ngInnerIfB, st, hnz] using hseq
  | false =>
      have hcondF : runTask p o T (.expr st ngCondB) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [hnz] using hcondB'
      have hstore := runStoreRetFalse p o T pbytes n extra i
        (by omega) hExtra hi64
      have hite := runTask_stmt_ite_false p o T st s100 ngCondB
        ngWhileLoopStmt ngStoreRetFalse
        (.ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra i with
            heap := numGrammarErrpHeapWith pbytes n i })) hcondF hstore
      have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
        (.ite s100 ngCondB ngWhileLoopStmt ngStoreRetFalse) ngSkip
        (.scalar (.bool false))
        ({ ngState pbytes n extra i with
          heap := numGrammarErrpHeapWith pbytes n i }) hite
      simpa [ngInnerIfB, st, hnz] using hseq

private theorem runBody8 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 400 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n)
    (hilt : i < n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody8) =
      ngOutcome pbytes n extra (ngInteger pbytes n i) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 398 + (n - i) ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond8 := runNG_cond8 p o T pbytes n i st (by omega) (by rfl)
    hin hi64 h0 h3
  have hcond8' : runTask p o T (.expr st ngCond8) =
      .ev (.ok (.scalar (.bool (ngIsZero (pbytes i)))) st) := hcond8
  cases h8 : ngIsZero (pbytes i) with
  | true =>
      have hcondT : runTask p o T (.expr st ngCond8) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [h8] using hcond8'
      have hi1_64 : i + 1 < 2 ^ 64 := by omega
      have hinc := runIncI p o T pbytes n extra i (by omega) hExtra hi1_64
      have hite := runTask_stmt_ite_true p o T st s100 ngCond8
        ngIncI ngInnerIfB
        (.ex (.normal (ngState pbytes n extra (i + 1)))) hcondT hinc
      have hbody9 := runBody9 p o (T + 1) pbytes n extra (i + 1)
        (by omega) hExtra hbound (by omega)
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond8 ngIncI ngInnerIfB) ngBody9
        (ngState pbytes n extra (i + 1)) _
        hite hbody9
      have hmodel : ngInteger pbytes n i = ngAfterInt pbytes n (i + 1) := by
        unfold ngInteger
        simp [h8]
      rw [hmodel]
      simpa [ngBody8, st] using hseq
  | false =>
      have hcondF : runTask p o T (.expr st ngCond8) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [h8] using hcond8'
      have hinner := runInnerIfB p o T pbytes n extra i
        (by omega) hExtra hbound hin hilt
      cases hnz : ngIsNonzeroDigit (pbytes i) with
      | true =>
          have hinnerN : runTask p o T (.stmt st ngInnerIfB) =
              .ex (.normal (ngState pbytes n extra
                (ngDigitScan pbytes n i))) := by
            have hb := hinner
            simp [hnz] at hb
            exact hb
          have hite := runTask_stmt_ite_false p o T st s100 ngCond8
            ngIncI ngInnerIfB
            (.ex (.normal (ngState pbytes n extra
              (ngDigitScan pbytes n i)))) hcondF hinnerN
          have hscan := ngDigitScan_bounds pbytes n i hin
          have hbody9 := runBody9 p o (T + 1) pbytes n extra
            (ngDigitScan pbytes n i)
            (by omega) hExtra hbound hscan.2
          have hseq := runTask_stmt_seq p o (T + 1) st s100
            (.ite s100 ngCond8 ngIncI ngInnerIfB) ngBody9
            (ngState pbytes n extra (ngDigitScan pbytes n i)) _
            hite hbody9
          have hmodel : ngInteger pbytes n i =
              ngAfterInt pbytes n (ngDigitScan pbytes n i) := by
            unfold ngInteger
            simp [h8, hnz]
          rw [hmodel]
          simpa [ngBody8, st] using hseq
      | false =>
          have hinnerF : runTask p o T (.stmt st ngInnerIfB) =
              .ex (.returned (.scalar (.bool false))
                { ngState pbytes n extra i with
                  heap := numGrammarErrpHeapWith pbytes n i }) := by
            have hb := hinner
            simp [hnz] at hb
            exact hb
          have hite := runTask_stmt_ite_false p o T st s100 ngCond8
            ngIncI ngInnerIfB _
            hcondF hinnerF
          have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
            (.ite s100 ngCond8 ngIncI ngInnerIfB) ngBody9
            (.scalar (.bool false)) _ hite
          have hmodel : ngInteger pbytes n i = (false, some i) := by
            unfold ngInteger
            simp [h8, hnz]
          rw [hmodel]
          simp only [ngOutcome]
          simpa [ngBody8, st] using hseq

private theorem runBody7 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 450 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody7) =
      ngOutcome pbytes n extra (ngAfterSign pbytes n i) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 448 + (n - i) ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond7 := runNG_cond7 p o T n i st (by omega) h1 h3
  cases h7 : decide (n ≤ i) with
  | true =>
      have hcondT : runTask p o T (.expr st ngCond7) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [h7] using hcond7
      have hstore := runStoreRetFalse p o T pbytes n extra i
        (by omega) hExtra hi64
      have hite := runTask_stmt_ite_true p o T st s100 ngCond7
        ngStoreRetFalse ngSkip
        (.ex (.returned (.scalar (.bool false))
          { ngState pbytes n extra i with
            heap := numGrammarErrpHeapWith pbytes n i })) hcondT hstore
      have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
        (.ite s100 ngCond7 ngStoreRetFalse ngSkip) ngBody8
        (.scalar (.bool false))
        ({ ngState pbytes n extra i with
          heap := numGrammarErrpHeapWith pbytes n i }) hite
      have hmodel : ngAfterSign pbytes n i = (false, some i) := by
        unfold ngAfterSign
        simp [h7]
      rw [hmodel]
      simp only [ngOutcome]
      simpa [ngBody7, st] using hseq
  | false =>
      have hcondF : runTask p o T (.expr st ngCond7) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [h7] using hcond7
      have hilt : i < n := by
        cases h : decide (n ≤ i) <;> simp_all
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCond7
        ngStoreRetFalse ngSkip (.ex (.normal st)) hcondF hskip
      have hbody8 := runBody8 p o (T + 1) pbytes n extra i
        (by omega) hExtra hbound hin hilt
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond7 ngStoreRetFalse ngSkip) ngBody8 st
        (ngOutcome pbytes n extra (ngInteger pbytes n i)) hite hbody8
      have hmodel : ngAfterSign pbytes n i = ngInteger pbytes n i := by
        unfold ngAfterSign
        simp [h7]
      rw [hmodel]
      simpa [ngBody7, st] using hseq

private def ngBody6Model (pbytes : Nat → UInt8) (n : Nat) (i : Nat) :
    Bool × Option Nat :=
  if decide (i < n) && ngIsMinus (pbytes i) then
    ngAfterSign pbytes n (i + 1)
  else
    ngAfterSign pbytes n i

private theorem runBody6 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 500 + (n - i) ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody6) =
      ngOutcome pbytes n extra (ngBody6Model pbytes n i) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 498 + (n - i) ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond6 := runNG_cond6 p o T pbytes n i st (by omega) (by rfl)
    hin hi64 h0 h1 h3
  have hcond6' : runTask p o T (.expr st ngCond6) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) && ngIsMinus (pbytes i)))) st) := hcond6
  cases h6 : (decide (i < n) && ngIsMinus (pbytes i)) with
  | true =>
      have hcondT : runTask p o T (.expr st ngCond6) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [h6] using hcond6'
      have hd : decide (i < n) = true := by
        cases d : decide (i < n) <;> simp_all
      have hilt : i < n := of_decide_eq_true hd
      have hi1_64 : i + 1 < 2 ^ 64 := by omega
      have hinc := runIncI p o T pbytes n extra i (by omega) hExtra hi1_64
      have hite := runTask_stmt_ite_true p o T st s100 ngCond6
        ngIncI ngSkip
        (.ex (.normal (ngState pbytes n extra (i + 1)))) hcondT hinc
      have hbody7 := runBody7 p o (T + 1) pbytes n extra (i + 1)
        (by omega) hExtra hbound (by omega)
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond6 ngIncI ngSkip) ngBody7
        (ngState pbytes n extra (i + 1)) _ hite hbody7
      have hmodel : ngBody6Model pbytes n i =
          ngAfterSign pbytes n (i + 1) := by
        unfold ngBody6Model
        simp [h6]
      rw [hmodel]
      simpa [ngBody6, st] using hseq
  | false =>
      have hcondF : runTask p o T (.expr st ngCond6) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [h6] using hcond6'
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCond6
        ngIncI ngSkip (.ex (.normal st)) hcondF hskip
      have hbody7 := runBody7 p o (T + 1) pbytes n extra i
        (by omega) hExtra hbound hin
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond6 ngIncI ngSkip) ngBody7 st
        (ngOutcome pbytes n extra (ngAfterSign pbytes n i)) hite hbody7
      have hmodel : ngBody6Model pbytes n i =
          ngAfterSign pbytes n i := by
        unfold ngBody6Model
        simp [h6]
      rw [hmodel]
      simpa [ngBody6, st] using hseq

private theorem runAssignZero (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 20 ≤ fuel) (hExtra : ngExtraOk extra) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngAssignZero) =
      .ex (.normal (ngState pbytes n extra 0)) := by
  let st := ngState pbytes n extra i
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 9 ≤ F := by omega
  have hz0 := evalNG_intLit_u64 p st 0 (by decide)
  have hrhs : runTask p o F (.expr st (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) st) :=
    runTask_expr_eval' p o F st (.intLit s100 Ty.u64 0) _ _ (by
      have hd : ngExprDepth (.intLit s100 Ty.u64 0) ≤ 10 := by ng_depth
      omega) hz0
  have hassign : Env.assign? st.env 3
      (.scalar (.int false 64 0)) = .ok (ngEnv n extra 0) := by
    simpa [st, ngState] using ngEnv_assign n extra i 0 hExtra
  have hass := runTask_stmt_assign p o F st s100 3
    (.intLit s100 Ty.u64 0) (.scalar (.int false 64 0)) st
    (ngEnv n extra 0) hrhs hassign
  simpa [ngAssignZero, st, ngState] using hass

private def ngE4 (pbytes : Nat → UInt8) (i : Nat) (extra : Env) : Env :=
  ⟨4, .manyPtr (numGrammarPtrAt i) Ty.u8, .const⟩ :: extra

private def ngE5 (pbytes : Nat → UInt8) (i : Nat) (extra : Env) : Env :=
  ⟨5, .vector Ty.u8 (ngLanes pbytes i), .const⟩ ::
    ngE4 pbytes i extra

private def ngE6 (pbytes : Nat → UInt8) (i : Nat) (extra : Env) : Env :=
  ⟨6, .scalar (.int false 16 (ngGeMask pbytes i)), .const⟩ ::
    ngE5 pbytes i extra

private def ngE7 (pbytes : Nat → UInt8) (i : Nat) (extra : Env) : Env :=
  ⟨7, .scalar (.int false 16 (ngLeMask pbytes i)), .const⟩ ::
    ngE6 pbytes i extra

private def ngE8 (pbytes : Nat → UInt8) (i : Nat) (extra : Env) : Env :=
  ⟨8, .scalar (.int false 16 (ngFastMask pbytes i)), .const⟩ ::
    ngE7 pbytes i extra

private def ngE9 (pbytes : Nat → UInt8) (i : Nat) (extra : Env) : Env :=
  ⟨9, .scalar (.int false 64 (ngFastRun pbytes i)), .const⟩ ::
    ngE8 pbytes i extra

private theorem ngE4_ok (pbytes : Nat → UInt8) (i : Nat) (extra : Env)
    (h : ngExtraOk extra) : ngExtraOk (ngE4 pbytes i extra) :=
  ngExtraOk_cons h (by decide) (by decide) (by decide) (by decide)

private theorem ngE5_ok (pbytes : Nat → UInt8) (i : Nat) (extra : Env)
    (h : ngExtraOk extra) : ngExtraOk (ngE5 pbytes i extra) :=
  ngExtraOk_cons (ngE4_ok pbytes i extra h)
    (by decide) (by decide) (by decide) (by decide)

private theorem ngE6_ok (pbytes : Nat → UInt8) (i : Nat) (extra : Env)
    (h : ngExtraOk extra) : ngExtraOk (ngE6 pbytes i extra) :=
  ngExtraOk_cons (ngE5_ok pbytes i extra h)
    (by decide) (by decide) (by decide) (by decide)

private theorem ngE7_ok (pbytes : Nat → UInt8) (i : Nat) (extra : Env)
    (h : ngExtraOk extra) : ngExtraOk (ngE7 pbytes i extra) :=
  ngExtraOk_cons (ngE6_ok pbytes i extra h)
    (by decide) (by decide) (by decide) (by decide)

private theorem ngE8_ok (pbytes : Nat → UInt8) (i : Nat) (extra : Env)
    (h : ngExtraOk extra) : ngExtraOk (ngE8 pbytes i extra) :=
  ngExtraOk_cons (ngE7_ok pbytes i extra h)
    (by decide) (by decide) (by decide) (by decide)

private theorem ngE9_ok (pbytes : Nat → UInt8) (i : Nat) (extra : Env)
    (h : ngExtraOk extra) : ngExtraOk (ngE9 pbytes i extra) :=
  ngExtraOk_cons (ngE8_ok pbytes i extra h)
    (by decide) (by decide) (by decide) (by decide)

private theorem ngEnv_lookup_front (n : Nat) (extra : Env) (i : Nat)
    (id : LocalId) (v : Val) :
    Env.lookup (ngEnv n (⟨id, v, .const⟩ :: extra) i) id =
      some ⟨id, v, .const⟩ := by
  simp [ngEnv, Env.lookup]

private theorem runInnerIf (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i r : Nat)
    (hfuel : 50 ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n)
    (hrle : r ≤ 16)
    (h1 : Env.lookup (ngState pbytes n extra i).env 1 =
      some ⟨1, .scalar (.int false 64 n), .const⟩)
    (h3 : Env.lookup (ngState pbytes n extra i).env 3 =
      some ⟨3, .scalar (.int false 64 i), .var⟩)
    (h9 : Env.lookup (ngState pbytes n extra i).env 9 =
      some ⟨9, .scalar (.int false 64 r), .const⟩) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngInnerIf) =
      if i + r = n then
        .ex (.returned (.scalar (.bool true)) (ngState pbytes n extra i))
      else
        .ex (.normal (ngState pbytes n extra i)) := by
  let st := ngState pbytes n extra i
  obtain ⟨G, rfl⟩ : ∃ G, fuel = G + 2 := ⟨fuel - 2, by omega⟩
  have hG : 48 ≤ G := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have hr64 : r < 2 ^ 64 := by omega
  have hsafe : i + r < 2 ^ 64 := by omega
  have hcond := runNG_condInner p o G n i r st (by omega)
    hi64 hr64 hsafe h1 h3 h9
  cases hsum : decide (i + r = n) with
  | true =>
      have hcondT : runTask p o G (.expr st ngCondInner) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [hsum] using hcond
      have hret := runRetTrue p o G st (by omega)
      have hite := runTask_stmt_ite_true p o G st s100 ngCondInner
        ngRetTrue ngSkip
        (.ex (.returned (.scalar (.bool true)) st)) hcondT hret
      have hsk := runSkip p o (G + 1) st (by omega)
      have hseq := runTask_stmt_seq_returned p o (G + 1) st s100
        (.ite s100 ngCondInner ngRetTrue ngSkip) ngSkip
        (.scalar (.bool true)) st hite
      have heq : i + r = n := of_decide_eq_true hsum
      simpa [ngInnerIf, st, heq] using hseq
  | false =>
      have hcondF : runTask p o G (.expr st ngCondInner) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [hsum] using hcond
      have hskip := runSkip p o G st (by omega)
      have hite := runTask_stmt_ite_false p o G st s100 ngCondInner
        ngRetTrue ngSkip (.ex (.normal st)) hcondF hskip
      have hsk := runSkip p o (G + 1) st (by omega)
      have hseq := runTask_stmt_seq p o (G + 1) st s100
        (.ite s100 ngCondInner ngRetTrue ngSkip) ngSkip st
        (.ex (.normal st)) hite hsk
      have hne : i + r ≠ n := by
        intro h; exact absurd (decide_eq_true h) (by simpa [hsum])
      simpa [ngInnerIf, st, hne] using hseq

private theorem runBlock4 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 200 ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBlock4) =
      if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true))
          (ngState pbytes n (ngE9 pbytes i extra) i))
      else
        .ex (.normal (ngState pbytes n (ngE9 pbytes i extra) i)) := by
  let st := ngState pbytes n extra i
  let extra4 := ngE4 pbytes i extra
  let extra5 := ngE5 pbytes i extra
  let extra6 := ngE6 pbytes i extra
  let extra7 := ngE7 pbytes i extra
  let extra8 := ngE8 pbytes i extra
  let extra9 := ngE9 pbytes i extra
  let st4 := ngState pbytes n extra4 i
  let st5 := ngState pbytes n extra5 i
  let st6 := ngState pbytes n extra6 i
  let st7 := ngState pbytes n extra7 i
  let st8 := ngState pbytes n extra8 i
  let st9 := ngState pbytes n extra9 i
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 6 := ⟨fuel - 6, by omega⟩
  have hF : 194 ≤ F := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have hExtra4 := ngE4_ok pbytes i extra hExtra
  have hExtra5 := ngE5_ok pbytes i extra hExtra
  have hExtra6 := ngE6_ok pbytes i extra hExtra
  have hExtra7 := ngE7_ok pbytes i extra hExtra
  have hExtra8 := ngE8_ok pbytes i extra hExtra
  have hExtra9 := ngE9_ok pbytes i extra hExtra
  -- decl 4 initialization
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hatEval := evalNG_atInit p pbytes n i st hin hi64 h0 h3
  have hatRun : runTask p o (F + 5) (.expr st ngAtInit) =
      .ev (.ok (.manyPtr (numGrammarPtrAt i) Ty.u8) st) :=
    runTask_expr_eval' p o (F + 5) st ngAtInit _ _ (by
      have hd : ngExprDepth ngAtInit ≤ 20 := by ng_depth
      omega) hatEval
  -- decl 5 initialization
  have h4 : Env.lookup st4.env 4 =
      some ⟨4, .manyPtr (numGrammarPtrAt i) Ty.u8, .const⟩ := by
    simp [st4, extra4, ngE4, ngState, ngEnv, Env.lookup]
  have hvEval := evalNG_vInit p pbytes n i st4 (by rfl)
    (by omega) h4
  have hvRun : runTask p o (F + 4) (.expr st4 ngVInit) =
      .ev (.ok (.vector Ty.u8 (ngLanes pbytes i)) st4) :=
    runTask_expr_eval' p o (F + 4) st4 ngVInit _ _ (by
      have hd : ngExprDepth ngVInit ≤ 20 := by ng_depth
      omega) hvEval
  -- decl 6 initialization
  have h5 : Env.lookup st5.env 5 =
      some ⟨5, .vector Ty.u8 (ngLanes pbytes i), .const⟩ := by
    simp [st5, extra5, ngE5, ngE4, ngState, ngEnv, Env.lookup]
  have hgeEval := evalNG_geInit p pbytes n i st5 (by rfl)
    (by omega) h5
  have hgeRun : runTask p o (F + 3) (.expr st5 ngGeInit) =
      .ev (.ok (.scalar (.int false 16 (ngGeMask pbytes i))) st5) :=
    runTask_expr_eval' p o (F + 3) st5 ngGeInit _ _ (by
      have hd : ngExprDepth ngGeInit ≤ 20 := by ng_depth
      omega) hgeEval
  -- decl 7 initialization
  have h5' : Env.lookup st6.env 5 =
      some ⟨5, .vector Ty.u8 (ngLanes pbytes i), .const⟩ := by
    simp [st6, extra6, ngE6, ngE5, ngE4, ngState, ngEnv, Env.lookup]
  have hleEval := evalNG_leInit p pbytes n i st6 (by rfl)
    (by omega) h5'
  have hleRun : runTask p o (F + 2) (.expr st6 ngLeInit) =
      .ev (.ok (.scalar (.int false 16 (ngLeMask pbytes i))) st6) :=
    runTask_expr_eval' p o (F + 2) st6 ngLeInit _ _ (by
      have hd : ngExprDepth ngLeInit ≤ 20 := by ng_depth
      omega) hleEval
  -- decl 8 initialization
  have h6 : Env.lookup st7.env 6 =
      some ⟨6, .scalar (.int false 16 (ngGeMask pbytes i)), .const⟩ := by
    simp [st7, extra7, ngE7, ngE6, ngE5, ngE4, ngState, ngEnv, Env.lookup]
  have h7 : Env.lookup st7.env 7 =
      some ⟨7, .scalar (.int false 16 (ngLeMask pbytes i)), .const⟩ := by
    simp [st7, extra7, ngE7, ngE6, ngE5, ngE4, ngState, ngEnv, Env.lookup]
  have hmEval := evalNG_mInit p pbytes n i st7 h6 h7
  have hmRun : runTask p o (F + 1) (.expr st7 ngMInit) =
      .ev (.ok (.scalar (.int false 16 (ngFastMask pbytes i))) st7) :=
    runTask_expr_eval' p o (F + 1) st7 ngMInit _ _ (by
      have hd : ngExprDepth ngMInit ≤ 20 := by ng_depth
      omega) hmEval
  -- decl 9 initialization
  have h8 : Env.lookup st8.env 8 =
      some ⟨8, .scalar (.int false 16 (ngFastMask pbytes i)), .const⟩ := by
    simp [st8, extra8, ngE8, ngE7, ngE6, ngE5, ngE4, ngState, ngEnv, Env.lookup]
  have hrunEval := evalNG_runInit p pbytes n i st8 h8
  have hrunRun : runTask p o F (.expr st8 ngRunInit) =
      .ev (.ok (.scalar (.int false 64 (ngFastRun pbytes i))) st8) :=
    runTask_expr_eval' p o F st8 ngRunInit _ _ (by
      have hd : ngExprDepth ngRunInit ≤ 20 := by ng_depth
      omega) hrunEval
  -- inner if
  have h1 := ngState_lookup1 pbytes n extra9 i hExtra9
  have h3' := ngState_lookup3 pbytes n extra9 i hExtra9
  have h9 : Env.lookup st9.env 9 =
      some ⟨9, .scalar (.int false 64 (ngFastRun pbytes i)), .const⟩ := by
    simp [st9, extra9, ngE9, ngE8, ngE7, ngE6, ngE5, ngE4, ngState, ngEnv,
      Env.lookup]
  have hinner := runInnerIf p o F pbytes n extra9 i (ngFastRun pbytes i)
    (by omega) hExtra9 hbound hin (ngFastRun_le pbytes i) h1 h3' h9
  -- assemble declarations
  have hdecl9 : runTask p o (F + 1)
      (.stmt st8 (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)) =
      if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9) := by
    have hst9eq : ({ st8 with
        env := ⟨9, .scalar (.int false 64 (ngFastRun pbytes i)), .const⟩ ::
          st8.env } : State) = st9 := rfl
    have hbody : runTask p o F
        (.stmt { st8 with
          env := ⟨9, .scalar (.int false 64 (ngFastRun pbytes i)), .const⟩ ::
            st8.env } ngInnerIf) =
        if i + ngFastRun pbytes i = n then
          .ex (.returned (.scalar (.bool true)) st9)
        else .ex (.normal st9) := by
      simpa [hst9eq, st9] using hinner
    have h := runTask_stmt_decl p o F st8 s100 .const 9 Ty.u64
      ngRunInit ngInnerIf (.scalar (.int false 64 (ngFastRun pbytes i)))
      st8
      (if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9)) hrunRun hbody
    simpa using h
  have hdecl8 : runTask p o (F + 2)
      (.stmt st7
        (.decl s100 .const 8 Ty.u16 ngMInit
          (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf))) =
      if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9) := by
    have hst8eq : ({ st7 with
        env := ⟨8, .scalar (.int false 16 (ngFastMask pbytes i)), .const⟩ ::
          st7.env } : State) = st8 := rfl
    have hbody : runTask p o (F + 1)
        (.stmt { st7 with
          env := ⟨8, .scalar (.int false 16 (ngFastMask pbytes i)), .const⟩ ::
            st7.env }
          (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)) =
        if i + ngFastRun pbytes i = n then
          .ex (.returned (.scalar (.bool true)) st9)
        else .ex (.normal st9) := by
      simpa [hst8eq] using hdecl9
    have h := runTask_stmt_decl p o (F + 1) st7 s100 .const 8 Ty.u16
      ngMInit
      (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)
      (.scalar (.int false 16 (ngFastMask pbytes i))) st7
      (if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9)) hmRun hbody
    rw [show F + 2 = (F + 1) + 1 by omega]
    simpa using h
  have hdecl7 : runTask p o (F + 3)
      (.stmt st6
        (.decl s100 .const 7 Ty.u16 ngLeInit
          (.decl s100 .const 8 Ty.u16 ngMInit
            (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)))) =
      if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9) := by
    have hst7eq : ({ st6 with
        env := ⟨7, .scalar (.int false 16 (ngLeMask pbytes i)), .const⟩ ::
          st6.env } : State) = st7 := rfl
    have hbody : runTask p o (F + 2)
        (.stmt { st6 with
          env := ⟨7, .scalar (.int false 16 (ngLeMask pbytes i)), .const⟩ ::
            st6.env }
          (.decl s100 .const 8 Ty.u16 ngMInit
            (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf))) =
        if i + ngFastRun pbytes i = n then
          .ex (.returned (.scalar (.bool true)) st9)
        else .ex (.normal st9) := by
      simpa [hst7eq] using hdecl8
    have h := runTask_stmt_decl p o (F + 2) st6 s100 .const 7 Ty.u16
      ngLeInit
      (.decl s100 .const 8 Ty.u16 ngMInit
        (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf))
      (.scalar (.int false 16 (ngLeMask pbytes i))) st6
      (if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9)) hleRun hbody
    rw [show F + 3 = (F + 2) + 1 by omega]
    simpa using h
  have hdecl6 : runTask p o (F + 4)
      (.stmt st5
        (.decl s100 .const 6 Ty.u16 ngGeInit
          (.decl s100 .const 7 Ty.u16 ngLeInit
            (.decl s100 .const 8 Ty.u16 ngMInit
              (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf))))) =
      if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9) := by
    have hst6eq : ({ st5 with
        env := ⟨6, .scalar (.int false 16 (ngGeMask pbytes i)), .const⟩ ::
          st5.env } : State) = st6 := rfl
    have hbody : runTask p o (F + 3)
        (.stmt { st5 with
          env := ⟨6, .scalar (.int false 16 (ngGeMask pbytes i)), .const⟩ ::
            st5.env }
          (.decl s100 .const 7 Ty.u16 ngLeInit
            (.decl s100 .const 8 Ty.u16 ngMInit
              (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)))) =
        if i + ngFastRun pbytes i = n then
          .ex (.returned (.scalar (.bool true)) st9)
        else .ex (.normal st9) := by
      simpa [hst6eq] using hdecl7
    have h := runTask_stmt_decl p o (F + 3) st5 s100 .const 6 Ty.u16
      ngGeInit
      (.decl s100 .const 7 Ty.u16 ngLeInit
        (.decl s100 .const 8 Ty.u16 ngMInit
          (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)))
      (.scalar (.int false 16 (ngGeMask pbytes i))) st5
      (if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9)) hgeRun hbody
    rw [show F + 4 = (F + 3) + 1 by omega]
    simpa using h
  have hdecl5 : runTask p o (F + 5)
      (.stmt st4
        (.decl s100 .const 5 (.vector 16 Ty.u8) ngVInit
          (.decl s100 .const 6 Ty.u16 ngGeInit
            (.decl s100 .const 7 Ty.u16 ngLeInit
              (.decl s100 .const 8 Ty.u16 ngMInit
                (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)))))) =
      if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9) := by
    have hst5eq : ({ st4 with
        env := ⟨5, .vector Ty.u8 (ngLanes pbytes i), .const⟩ ::
          st4.env } : State) = st5 := rfl
    have hbody : runTask p o (F + 4)
        (.stmt { st4 with
          env := ⟨5, .vector Ty.u8 (ngLanes pbytes i), .const⟩ ::
            st4.env }
          (.decl s100 .const 6 Ty.u16 ngGeInit
            (.decl s100 .const 7 Ty.u16 ngLeInit
              (.decl s100 .const 8 Ty.u16 ngMInit
                (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf))))) =
        if i + ngFastRun pbytes i = n then
          .ex (.returned (.scalar (.bool true)) st9)
        else .ex (.normal st9) := by
      simpa [hst5eq] using hdecl6
    have h := runTask_stmt_decl p o (F + 4) st4 s100 .const 5
      (.vector 16 Ty.u8) ngVInit
      (.decl s100 .const 6 Ty.u16 ngGeInit
        (.decl s100 .const 7 Ty.u16 ngLeInit
          (.decl s100 .const 8 Ty.u16 ngMInit
            (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf))))
      (.vector Ty.u8 (ngLanes pbytes i)) st4
      (if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9)) hvRun hbody
    rw [show F + 5 = (F + 4) + 1 by omega]
    simpa using h
  have hdecl4 : runTask p o (F + 6)
      (.stmt st
        (.decl s100 .const 4 (.manyPtr true Ty.u8) ngAtInit
          (.decl s100 .const 5 (.vector 16 Ty.u8) ngVInit
            (.decl s100 .const 6 Ty.u16 ngGeInit
              (.decl s100 .const 7 Ty.u16 ngLeInit
                (.decl s100 .const 8 Ty.u16 ngMInit
                  (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf))))))) =
      if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9) := by
    have hst4eq : ({ st with
        env := ⟨4, .manyPtr (numGrammarPtrAt i) Ty.u8, .const⟩ ::
          st.env } : State) = st4 := rfl
    have hbody : runTask p o (F + 5)
        (.stmt { st with
          env := ⟨4, .manyPtr (numGrammarPtrAt i) Ty.u8, .const⟩ ::
            st.env }
          (.decl s100 .const 5 (.vector 16 Ty.u8) ngVInit
            (.decl s100 .const 6 Ty.u16 ngGeInit
              (.decl s100 .const 7 Ty.u16 ngLeInit
                (.decl s100 .const 8 Ty.u16 ngMInit
                  (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)))))) =
        if i + ngFastRun pbytes i = n then
          .ex (.returned (.scalar (.bool true)) st9)
        else .ex (.normal st9) := by
      simpa [hst4eq] using hdecl5
    have h := runTask_stmt_decl p o (F + 5) st s100 .const 4
      (.manyPtr true Ty.u8) ngAtInit
      (.decl s100 .const 5 (.vector 16 Ty.u8) ngVInit
        (.decl s100 .const 6 Ty.u16 ngGeInit
          (.decl s100 .const 7 Ty.u16 ngLeInit
            (.decl s100 .const 8 Ty.u16 ngMInit
              (.decl s100 .const 9 Ty.u64 ngRunInit ngInnerIf)))))
      (.manyPtr (numGrammarPtrAt i) Ty.u8) st
      (if i + ngFastRun pbytes i = n then
        .ex (.returned (.scalar (.bool true)) st9)
      else .ex (.normal st9)) hatRun hbody
    have hfuel_eq : F + 6 = (F + 5) + 1 := by omega
    rw [hfuel_eq]
    change runTask p o ((F + 5) + 1)
        (Task.stmt st ngBlock4) =
      if i + ngFastRun pbytes i = n then
        TaskRes.ex (Exit.returned (Val.scalar (SVal.bool true)) st9)
      else TaskRes.ex (Exit.normal st9)
    simp only [ngBlock4]
    exact h
  simpa [ngBlock4, st, st9, extra9] using hdecl4
private theorem runAssignLit (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i j : Nat)
    (hfuel : 20 ≤ fuel) (hExtra : ngExtraOk extra) (hj : j < 2 ^ 64) :
    runTask p o fuel
        (.stmt (ngState pbytes n extra i)
          (.assign s100 3 (.intLit s100 Ty.u64 j))) =
      .ex (.normal (ngState pbytes n extra j)) := by
  let st := ngState pbytes n extra i
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 := ⟨fuel - 1, by omega⟩
  have hF : 19 ≤ F := by omega
  have hjE := evalNG_intLit_u64 p st j hj
  have hrhs : runTask p o F (.expr st (.intLit s100 Ty.u64 j)) =
      .ev (.ok (.scalar (.int false 64 j)) st) :=
    runTask_expr_eval' p o F st (.intLit s100 Ty.u64 j) _ _ (by
      have hd : ngExprDepth (.intLit s100 Ty.u64 j) ≤ 10 := by ng_depth
      omega) hjE
  have hassign : Env.assign? st.env 3
      (.scalar (.int false 64 j)) = .ok (ngEnv n extra j) := by
    simpa [st, ngState] using ngEnv_assign n extra i j hExtra
  have hass := runTask_stmt_assign p o F st s100 3
    (.intLit s100 Ty.u64 j) (.scalar (.int false 64 j)) st
    (ngEnv n extra j) hrhs hassign
  simpa [st, ngState] using hass

private theorem runThen2 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (i : Nat) (hfuel : 22 ≤ fuel) (hExtra : ngExtraOk extra) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngThen2) =
      .ex (.normal (ngState pbytes n extra 1)) := by
  obtain ⟨S, rfl⟩ : ∃ S, fuel = S + 1 := ⟨fuel - 1, by omega⟩
  have hS : 21 ≤ S := by omega
  have hass := runAssignLit p o S pbytes n extra i 1 (by omega)
    hExtra (by decide)
  have hsk := runSkip p o S (ngState pbytes n extra 1) (by omega)
  have hseq := runTask_stmt_seq p o S (ngState pbytes n extra i) s100
    (.assign s100 3 (.intLit s100 Ty.u64 1)) ngSkip
    (ngState pbytes n extra 1)
    (.ex (.normal (ngState pbytes n extra 1))) hass hsk
  simpa [ngThen2] using hseq

private theorem runBody5 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 600 + n ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) :
    runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody5) =
      ngOutcome pbytes n extra (ngBody6Model pbytes n 0) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 598 + n ≤ T := by omega
  have hzero := runAssignZero p o (T + 1) pbytes n extra i
    (by omega) hExtra
  have hbody6 := runBody6 p o (T + 1) pbytes n extra 0
    (by omega) hExtra hbound (by omega)
  have hseq := runTask_stmt_seq p o (T + 1) st s100 ngAssignZero ngBody6
    (ngState pbytes n extra 0)
    (ngOutcome pbytes n extra (ngBody6Model pbytes n 0)) hzero hbody6
  simpa [ngBody5, st] using hseq

private def ngBody4Model (pbytes : Nat → UInt8) (n : Nat) (i : Nat) :
    Bool × Option Nat :=
  if ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
      decide (i + ngFastRun pbytes i = n)) then
    (true, none)
  else
    ngScalar pbytes n

private def ngBody3Model (pbytes : Nat → UInt8) (n : Nat) (i : Nat) :
    Bool × Option Nat :=
  if (((decide (i < n) && ngIsZero (pbytes i)) && decide (i + 1 = n)) ||
      ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
        decide (i + ngFastRun pbytes i = n))) then
    (true, none)
  else
    ngScalar pbytes n

private theorem cond4_bool_eq (n i : Nat) (b : UInt8) :
    ((decide (i < n) && decide (0x31 ≤ b.toNat)) &&
        decide (b.toNat ≤ 0x39)) =
      (decide (i < n) && ngIsNonzeroDigit b) := by
  rw [ngIsNonzeroDigit_eq]
  simp [Bool.and_assoc]

private theorem ngBody4Model_scalar (pbytes : Nat → UInt8) (n i : Nat)
    (h : ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
        decide (i + ngFastRun pbytes i = n)) = false) :
    ngBody4Model pbytes n i = ngScalar pbytes n := by
  unfold ngBody4Model
  simp [h]

private theorem ngBody4Model_true (pbytes : Nat → UInt8) (n i : Nat)
    (h : ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
        decide (i + ngFastRun pbytes i = n)) = true) :
    ngBody4Model pbytes n i = (true, none) := by
  unfold ngBody4Model
  simp [h]

private theorem ngBody3Model_of_true (pbytes : Nat → UInt8) (n i : Nat)
    (h : (((decide (i < n) && ngIsZero (pbytes i)) && decide (i + 1 = n)) ||
        ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
          decide (i + ngFastRun pbytes i = n))) = true) :
    ngBody3Model pbytes n i = (true, none) := by
  unfold ngBody3Model
  simp [h]

private theorem ngBody3Model_of_false (pbytes : Nat → UInt8) (n i : Nat)
    (h : (((decide (i < n) && ngIsZero (pbytes i)) && decide (i + 1 = n)) ||
        ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
          decide (i + ngFastRun pbytes i = n))) = false) :
    ngBody3Model pbytes n i = ngScalar pbytes n := by
  unfold ngBody3Model
  simp [h]

private theorem ngBody6Model_zero (pbytes : Nat → UInt8) (n : Nat) :
    ngBody6Model pbytes n 0 = ngScalar pbytes n := by
  unfold ngBody6Model ngScalar
  cases h : (decide (0 < n) && ngIsMinus (pbytes 0)) with
  | true => simp [h]
  | false => simp [h]

private theorem runBody4 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 700 + n ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    ngAccepts pbytes n (ngBody4Model pbytes n i)
      (runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody4)) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 698 + n ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have hi1 : i + 1 < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond4 := runNG_cond4 p o T pbytes n i st (by omega) (by rfl)
    hin hi64 h0 h1 h3
  have hcond4' : runTask p o T (.expr st ngCond4) =
      .ev (.ok (.scalar (.bool
        (decide (i < n) && ngIsNonzeroDigit (pbytes i)))) st) := by
    have hc := hcond4
    rw [cond4_bool_eq n i (pbytes i)] at hc
    exact hc
  cases hc4 : (decide (i < n) && ngIsNonzeroDigit (pbytes i)) with
  | false =>
      have hcondF : runTask p o T (.expr st ngCond4) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [hc4] using hcond4'
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCond4
        ngBlock4 ngSkip (.ex (.normal st)) hcondF hskip
      have hbody5 := runBody5 p o (T + 1) pbytes n extra i
        (by omega) hExtra hbound
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond4 ngBlock4 ngSkip) ngBody5 st
        (ngOutcome pbytes n extra (ngBody6Model pbytes n 0))
        hite hbody5
      have hmodel : ngBody4Model pbytes n i = ngScalar pbytes n := by
        unfold ngBody4Model
        simp [hc4]
      have hres : runTask p o (T + 2)
          (.stmt st ngBody4) = ngOutcome pbytes n extra (ngScalar pbytes n) := by
        have hseq' : runTask p o (T + 2) (.stmt st ngBody4) =
            ngOutcome pbytes n extra (ngBody6Model pbytes n 0) := by
          simpa [ngBody4] using hseq
        simpa [ngBody6Model_zero] using hseq'
      rw [hmodel]
      simpa [st, hres] using ngOutcome_accepts pbytes n extra (ngScalar pbytes n)
  | true =>
      have hcondT : runTask p o T (.expr st ngCond4) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [hc4] using hcond4'
      have hd : decide (i < n) = true := by
        cases d : decide (i < n) <;> simp_all
      have hilt : i < n := of_decide_eq_true hd
      have hblock := runBlock4 p o T pbytes n extra i (by omega)
        hExtra hbound hin
      by_cases hfast : i + ngFastRun pbytes i = n
      · have hblockT : runTask p o T (.stmt st ngBlock4) =
            .ex (.returned (.scalar (.bool true))
              (ngState pbytes n (ngE9 pbytes i extra) i)) := by
          have hb := hblock
          simp [hfast] at hb
          exact hb
        have hite := runTask_stmt_ite_true p o T st s100 ngCond4
          ngBlock4 ngSkip
          (.ex (.returned (.scalar (.bool true))
            (ngState pbytes n (ngE9 pbytes i extra) i)))
          hcondT hblockT
        have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
          (.ite s100 ngCond4 ngBlock4 ngSkip) ngBody5
          (.scalar (.bool true))
          (ngState pbytes n (ngE9 pbytes i extra) i) hite
        have hres : runTask p o (T + 2)
            (.stmt st ngBody4) =
            .ex (.returned (.scalar (.bool true))
              (ngState pbytes n (ngE9 pbytes i extra) i)) := by
          simpa [ngBody4] using hseq
        have hmodel : ngBody4Model pbytes n i = (true, none) := by
          unfold ngBody4Model
          have htrue : ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
              decide (i + ngFastRun pbytes i = n)) = true := by
            simp [hc4, hfast]
          simp [htrue]
        rw [hmodel]
        refine ⟨ngState pbytes n (ngE9 pbytes i extra) i, ?_, ?_, ?_, ?_⟩
        · simpa [st, hres]
        · simp [ngState]
        · simp [ngState]
        · simp [ngState]
      · have hblockN : runTask p o T (.stmt st ngBlock4) =
            .ex (.normal
              (ngState pbytes n (ngE9 pbytes i extra) i)) := by
          have hb := hblock
          simp [hfast] at hb
          exact hb
        have hite := runTask_stmt_ite_true p o T st s100 ngCond4
          ngBlock4 ngSkip
          (.ex (.normal (ngState pbytes n (ngE9 pbytes i extra) i)))
          hcondT hblockN
        have hbody5 := runBody5 p o (T + 1) pbytes n
          (ngE9 pbytes i extra) i (by omega)
          (ngE9_ok pbytes i extra hExtra) hbound
        have hseq := runTask_stmt_seq p o (T + 1) st s100
          (.ite s100 ngCond4 ngBlock4 ngSkip) ngBody5
          (ngState pbytes n (ngE9 pbytes i extra) i)
          (ngOutcome pbytes n (ngE9 pbytes i extra)
            (ngBody6Model pbytes n 0)) hite hbody5
        have hres : runTask p o (T + 2)
            (.stmt st ngBody4) =
            ngOutcome pbytes n (ngE9 pbytes i extra) (ngScalar pbytes n) := by
          have hseq' : runTask p o (T + 2) (.stmt st ngBody4) =
              ngOutcome pbytes n (ngE9 pbytes i extra)
                (ngBody6Model pbytes n 0) := by
            simpa [ngBody4] using hseq
          simpa [ngBody6Model_zero] using hseq'
        have hmodel : ngBody4Model pbytes n i = ngScalar pbytes n := by
          unfold ngBody4Model
          have hfalse : ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
              decide (i + ngFastRun pbytes i = n)) = false := by
            rw [hc4]
            simp [hfast]
          simp [hfalse]
        rw [hmodel]
        simpa [st, hres] using
          ngOutcome_accepts pbytes n (ngE9 pbytes i extra) (ngScalar pbytes n)

private theorem runBody3 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env) (i : Nat)
    (hfuel : 800 + n ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) (hin : i ≤ n) :
    ngAccepts pbytes n (ngBody3Model pbytes n i)
      (runTask p o fuel (.stmt (ngState pbytes n extra i) ngBody3)) := by
  let st := ngState pbytes n extra i
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 798 + n ≤ T := by omega
  have hi64 : i < 2 ^ 64 := by omega
  have hi1 : i + 1 < 2 ^ 64 := by omega
  have h0 := ngState_lookup0 pbytes n extra i hExtra
  have h1 := ngState_lookup1 pbytes n extra i hExtra
  have h3 := ngState_lookup3 pbytes n extra i hExtra
  have hcond3 := runNG_cond3 p o T pbytes n i st (by omega) (by rfl)
    hin hi1 h0 h1 h3
  have hcond3' : runTask p o T (.expr st ngCond3) =
      .ev (.ok (.scalar (.bool
        (((decide (i < n) && ngIsZero (pbytes i)) &&
          decide (i + 1 = n))))) st) := hcond3
  cases h3c : (((decide (i < n) && ngIsZero (pbytes i)) &&
      decide (i + 1 = n))) with
  | true =>
      have hcondT : runTask p o T (.expr st ngCond3) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [h3c] using hcond3'
      have hret := runRetTrue p o T st (by omega)
      have hite := runTask_stmt_ite_true p o T st s100 ngCond3
        ngRetTrue ngSkip
        (.ex (.returned (.scalar (.bool true)) st)) hcondT hret
      have hseq := runTask_stmt_seq_returned p o (T + 1) st s100
        (.ite s100 ngCond3 ngRetTrue ngSkip) ngBody4
        (.scalar (.bool true)) st hite
      have hres : runTask p o (T + 2) (.stmt st ngBody3) =
          .ex (.returned (.scalar (.bool true)) st) := by
        simpa [ngBody3] using hseq
      have hmodel : ngBody3Model pbytes n i = (true, none) := by
        unfold ngBody3Model
        have htrue : (((decide (i < n) && ngIsZero (pbytes i)) &&
            decide (i + 1 = n)) ||
            ((decide (i < n) && ngIsNonzeroDigit (pbytes i)) &&
              decide (i + ngFastRun pbytes i = n))) = true := by
          simp [h3c]
        simp [htrue]
      rw [hmodel]
      refine ⟨st, ?_, ?_, ?_, ?_⟩
      · simpa [st, hres]
      · simp [st, ngState]
      · simp [st, ngState]
      · simp [st, ngState]
  | false =>
      have hcondF : runTask p o T (.expr st ngCond3) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [h3c] using hcond3'
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCond3
        ngRetTrue ngSkip (.ex (.normal st)) hcondF hskip
      have hbody4 := runBody4 p o (T + 1) pbytes n extra i
        (by omega) hExtra hbound hin
      rcases hbody4 with ⟨st', hrun4, hdef, hnext, hheap⟩
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond3 ngRetTrue ngSkip) ngBody4 st
        (.ex (.returned (.scalar (.bool (ngBody4Model pbytes n i).1)) st'))
        hite hrun4
      have hres : runTask p o (T + 2) (.stmt st ngBody3) =
          .ex (.returned (.scalar (.bool (ngBody4Model pbytes n i).1)) st') := by
        simpa [ngBody3] using hseq
      have hmodel : ngBody3Model pbytes n i = ngBody4Model pbytes n i := by
        unfold ngBody3Model ngBody4Model
        simp [h3c]
      rw [hmodel]
      exact ⟨st', hres, hdef, hnext, hheap⟩

private theorem numGrammarModel_by_sign (pbytes : Nat → UInt8) (n : Nat) :
    numGrammarModel pbytes n =
      if (decide (0 < n) && ngIsMinus (pbytes 0)) then
        ngBody3Model pbytes n 1
      else
        ngBody3Model pbytes n 0 := by
  unfold numGrammarModel ngFastCond ngBody3Model ngScalar ngAfterSign
  cases hsign : (decide (0 < n) && ngIsMinus (pbytes 0)) with
  | true =>
      simp [hsign, ngIsZero_eq]
  | false =>
      simp [hsign, ngIsZero_eq]

private theorem runBody2 (p : Program) (o : ExternOracle)
    (fuel : Nat) (pbytes : Nat → UInt8) (n : Nat) (extra : Env)
    (hfuel : 900 + n ≤ fuel)
    (hExtra : ngExtraOk extra) (hbound : n + 16 < 2 ^ 64) :
    ngAccepts pbytes n (numGrammarModel pbytes n)
      (runTask p o fuel (.stmt (ngState pbytes n extra 0) ngBody2)) := by
  let st := ngState pbytes n extra 0
  obtain ⟨T, rfl⟩ : ∃ T, fuel = T + 2 := ⟨fuel - 2, by omega⟩
  have hT : 898 + n ≤ T := by omega
  have h0 := ngState_lookup0 pbytes n extra 0 hExtra
  have h1 := ngState_lookup1 pbytes n extra 0 hExtra
  have hcond2 := runNG_cond2 p o T pbytes n st (by omega) (by rfl) h0 h1
  have hcond2' : runTask p o T (.expr st ngCond2) =
      .ev (.ok (.scalar (.bool
        (decide (0 < n) && ngIsMinus (pbytes 0)))) st) := hcond2
  cases h2 : (decide (0 < n) && ngIsMinus (pbytes 0)) with
  | true =>
      have hcondT : runTask p o T (.expr st ngCond2) =
          .ev (.ok (.scalar (.bool true)) st) := by
        simpa [h2] using hcond2'
      have hthen := runThen2 p o T pbytes n extra 0 (by omega) hExtra
      have hite := runTask_stmt_ite_true p o T st s100 ngCond2
        ngThen2 ngSkip
        (.ex (.normal (ngState pbytes n extra 1))) hcondT hthen
      have hnpos : 1 ≤ n := by
        have hd : decide (0 < n) = true := by
          have h := h2
          simp only [Bool.and_eq_true] at h
          exact h.1
        have hpos : 0 < n := of_decide_eq_true hd
        omega
      have hbody3 := runBody3 p o (T + 1) pbytes n extra 1
        (by omega) hExtra hbound hnpos
      rcases hbody3 with ⟨st', hrun3, hdef, hnext, hheap⟩
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond2 ngThen2 ngSkip) ngBody3
        (ngState pbytes n extra 1)
        (.ex (.returned (.scalar (.bool (ngBody3Model pbytes n 1).1)) st'))
        hite hrun3
      have hres : runTask p o (T + 2) (.stmt st ngBody2) =
          .ex (.returned (.scalar (.bool (ngBody3Model pbytes n 1).1)) st') := by
        simpa [ngBody2] using hseq
      have hmodel : numGrammarModel pbytes n = ngBody3Model pbytes n 1 := by
        rw [numGrammarModel_by_sign pbytes n]
        simp [h2]
      rw [hmodel]
      exact ⟨st', hres, hdef, hnext, hheap⟩
  | false =>
      have hcondF : runTask p o T (.expr st ngCond2) =
          .ev (.ok (.scalar (.bool false)) st) := by
        simpa [h2] using hcond2'
      have hskip := runSkip p o T st (by omega)
      have hite := runTask_stmt_ite_false p o T st s100 ngCond2
        ngThen2 ngSkip (.ex (.normal st)) hcondF hskip
      have hbody3 := runBody3 p o (T + 1) pbytes n extra 0
        (by omega) hExtra hbound (by omega)
      rcases hbody3 with ⟨st', hrun3, hdef, hnext, hheap⟩
      have hseq := runTask_stmt_seq p o (T + 1) st s100
        (.ite s100 ngCond2 ngThen2 ngSkip) ngBody3 st
        (.ex (.returned (.scalar (.bool (ngBody3Model pbytes n 0).1)) st'))
        hite hrun3
      have hres : runTask p o (T + 2) (.stmt st ngBody2) =
          .ex (.returned (.scalar (.bool (ngBody3Model pbytes n 0).1)) st') := by
        simpa [ngBody2] using hseq
      have hmodel : numGrammarModel pbytes n = ngBody3Model pbytes n 0 := by
        rw [numGrammarModel_by_sign pbytes n]
        simp [h2]
      rw [hmodel]
      exact ⟨st', hres, hdef, hnext, hheap⟩

private def ngParamState (pbytes : Nat → UInt8) (n : Nat) : State :=
  { env := ngParams n
    heap := numGrammarStartHeap pbytes n
    defers := []
    nextAlloc := 0 }

private theorem runNumBody (p : Program) (o : ExternOracle)
    (pbytes : Nat → UInt8) (n : Nat) (hbound : n + 16 < 2 ^ 64) :
    ngAccepts pbytes n (numGrammarModel pbytes n)
      (runTask p o (998 + n)
        (.stmt (ngParamState pbytes n) ngBody)) := by
  let stParam := ngParamState pbytes n
  have hExtra0 : ngExtraOk ([] : Env) := by
    simp [ngExtraOk, Env.lookup]
  have hinitEval : evalNGExpr p stParam (.intLit s100 Ty.u64 0) =
      some (.scalar (.int false 64 0), stParam) :=
    evalNG_intLit_u64 p stParam 0 (by decide)
  have hinit : runTask p o (997 + n) (.expr stParam (.intLit s100 Ty.u64 0)) =
      .ev (.ok (.scalar (.int false 64 0)) stParam) :=
    runTask_expr_eval' p o (997 + n) stParam (.intLit s100 Ty.u64 0)
      _ _ (by
        have hd : ngExprDepth (.intLit s100 Ty.u64 0) ≤ 10 := by ng_depth
        omega) hinitEval
  have hbody2 := runBody2 p o (997 + n) pbytes n [] (by omega)
    hExtra0 hbound
  have hst0eq : ({ stParam with
      env := ⟨3, .scalar (.int false 64 0), .var⟩ :: stParam.env } : State) =
      ngState pbytes n [] 0 := by
    simp [stParam, ngParamState, ngState, ngEnv, ngParams]
  have hbody2' : ngAccepts pbytes n (numGrammarModel pbytes n)
      (runTask p o (997 + n)
        (.stmt { stParam with
          env := ⟨3, .scalar (.int false 64 0), .var⟩ :: stParam.env }
          ngBody2)) := by
    simpa [hst0eq] using hbody2
  rcases hbody2' with ⟨st', hrun2, hdef, hnext, hheap⟩
  have hdecl : runTask p o (998 + n) (.stmt stParam ngBody) =
      .ex (.returned (.scalar (.bool (numGrammarModel pbytes n).1)) st') := by
    have h := runTask_stmt_decl p o (997 + n) stParam s100 .var 3 Ty.u64
      (.intLit s100 Ty.u64 0) ngBody2
      (.scalar (.int false 64 0)) stParam
      (.ex (.returned (.scalar (.bool (numGrammarModel pbytes n).1)) st'))
      hinit hrun2
    rw [show 998 + n = (997 + n) + 1 by omega]
    simpa [ngBody] using h
  exact ⟨st', hdecl, hdef, hnext, hheap⟩

theorem numGrammar_program_denotation (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 16 < 2 ^ 64) :
    ∃ v st,
      call numGrammarProgram ExternOracle.never (numGrammarFuel n) 0
          [numGrammarPVal pbytes n, numGrammarNVal n, numGrammarErrpVal]
          (numGrammarStartState pbytes n) = .ok v st ∧
      v = .scalar (.bool (numGrammarModel pbytes n).1) ∧
      st = { initialState with heap :=
        match (numGrammarModel pbytes n).2 with
        | none => numGrammarStartHeap pbytes n
        | some w => numGrammarErrpHeapWith pbytes n w } := by
  let p := numGrammarProgram
  let o := ExternOracle.never
  let f := numGrammarFunc
  let stCall := numGrammarStartState pbytes n
  let v : Val := .scalar (.bool (numGrammarModel pbytes n).1)
  obtain ⟨st', hrunBody, hdef, hnext, hheap⟩ :=
    runNumBody p o pbytes n hbound
  have hfunc : p.func? 0 = some f := by
    simp [p, f, numGrammarProgram, numGrammarFunc, Program.func?]
  have hparams : Env.ofParams f.params
      [numGrammarPVal pbytes n, numGrammarNVal n, numGrammarErrpVal] =
      ngParams n := by
    simp [f, numGrammarFunc, Env.ofParams, ngParams, numGrammarPVal,
      numGrammarNVal, numGrammarErrpVal, ngPVal]
  let stBlockStart : State :=
    { stCall with
      env := Env.ofParams f.params
        [numGrammarPVal pbytes n, numGrammarNVal n, numGrammarErrpVal]
      defers := [] }
  have hstBlockStart : stBlockStart = ngParamState pbytes n := by
    simp [stBlockStart, stCall, numGrammarStartState, ngParamState,
      numGrammarStartHeap, initialState, hparams, ngParams]
  have hbodyBlock : runTask p o (999 + n)
      (.stmt stBlockStart (.block f.span f.body)) =
      .ex (.returned v { st' with defers := stBlockStart.defers }) := by
    have h_body : f.body = ngBody := ngBody_eq
    have hb : runTask p o (998 + n)
        (.stmt { stBlockStart with defers := [] } f.body) =
        .ex (.returned v st') := by
      have hst : ({ stBlockStart with defers := [] } : State) =
          ngParamState pbytes n := by
        simpa using hstBlockStart
      rw [hst, h_body]
      simpa [v] using hrunBody
    have hb' : runTask p o (997 + n + 1)
        (.stmt { stBlockStart with defers := [] } f.body) =
        .ex (.returned v st') := by
      rwa [show 997 + n + 1 = 998 + n by omega]
    have h := runTask_stmt_block_returned p o (997 + n) stBlockStart
      f.span f.body v st' hb' hdef
    rw [show 999 + n = (997 + n) + 2 by omega]
    simpa using h
  have hlen : ([numGrammarPVal pbytes n, numGrammarNVal n,
      numGrammarErrpVal] : List Val).length = f.params.length := by
    simp [f, numGrammarFunc]
  have hty : v.hasTy f.ret = true := by
    simp [v, f, numGrammarFunc, Val.hasTy, Val.ty?, ty_beq_self]
  have hcall := runTask_call_returned p o (999 + n) 0
    [numGrammarPVal pbytes n, numGrammarNVal n, numGrammarErrpVal]
    stCall f v { st' with defers := stBlockStart.defers }
    hfunc hlen (by simpa [stBlockStart] using hbodyBlock) hty
  let finalSt : State :=
    { st' with env := stCall.env, defers := stCall.defers }
  have hcall' : runTask p o (1000 + n)
      (.call 0 [numGrammarPVal pbytes n, numGrammarNVal n,
        numGrammarErrpVal] stCall) =
      .run (.ok v finalSt) := by
    rw [show 1000 + n = (999 + n) + 1 by omega]
    simpa [finalSt, stBlockStart, stCall, numGrammarStartState,
      initialState, hdef] using hcall
  refine ⟨v, finalSt, ?_, ?_, ?_⟩
  · simp only [call]
    have hcall'' : runTask p o (numGrammarFuel n)
        (.call 0 [numGrammarPVal pbytes n, numGrammarNVal n,
          numGrammarErrpVal] stCall) = .run (.ok v finalSt) := by
      simpa [numGrammarFuel] using hcall'
    rw [hcall'']
    rfl
  · rfl
  · cases st' with
    | mk env hp defs na =>
        simp at hdef hnext hheap
        simp [finalSt, stCall, numGrammarStartState, initialState,
          hdef, hnext, hheap]

theorem numGrammar_program_wf : numGrammarProgram.wf = true := by decide

theorem witness_numGrammar_accept_zero :
    numGrammarModel (fun _ => 0x30) 1 = (true, none) := by
  decide

theorem witness_numGrammar_accept_minus_zero :
    numGrammarModel (fun j => if j = 0 then 0x2D else 0x30) 2 =
      (true, none) := by
  decide

theorem witness_numGrammar_accept_three_digits :
    numGrammarModel
      (fun j => if j = 0 then 0x31 else if j = 1 then 0x32 else
        if j = 2 then 0x33 else 0x00) 3 = (true, none) := by
  decide

theorem witness_numGrammar_accept_fraction_exponent :
    numGrammarModel
      (fun j => if j = 0 then 0x31 else if j = 1 then 0x2E else
        if j = 2 then 0x35 else if j = 3 then 0x65 else
          if j = 4 then 0x33 else 0x00) 5 = (true, none) := by
  decide

theorem witness_numGrammar_accept_sixteen_digits :
    numGrammarModel (fun j => UInt8.ofNat (0x31 + j % 9)) 16 =
      (true, none) := by
  decide

theorem witness_numGrammar_reject_leading_zero :
    numGrammarModel (fun j => if j = 0 then 0x30 else 0x31) 2 =
      (false, some 1) := by
  decide

theorem witness_numGrammar_reject_sign_only :
    numGrammarModel (fun _ => 0x2D) 1 = (false, some 1) := by
  decide

theorem witness_numGrammar_reject_exponent_marker :
    numGrammarModel (fun j => if j = 0 then 0x31 else 0x65) 2 =
      (false, some 2) := by
  decide

theorem witness_ctz_zero_fuel :
    ctzNatAux 0 16 = 16 := by
  decide

theorem witness_ctz_nonzero :
    ctzNatAux 4 16 = 2 := by
  decide

#print axioms numGrammar_program_wf
#print axioms numGrammar_program_denotation
#print axioms witness_numGrammar_accept_zero
#print axioms witness_numGrammar_accept_minus_zero
#print axioms witness_numGrammar_accept_three_digits
#print axioms witness_numGrammar_accept_fraction_exponent
#print axioms witness_numGrammar_accept_sixteen_digits
#print axioms witness_numGrammar_reject_leading_zero
#print axioms witness_numGrammar_reject_sign_only
#print axioms witness_numGrammar_reject_exponent_marker
#print axioms witness_ctz_zero_fuel
#print axioms witness_ctz_nonzero

end Zjson.Theory.ZigSubset.SourceClosure
