/-
Source-level denotation for the pinned `sliceLessThan` helper in
`python/src/zigolean_dumps.zig:986-1054`.

The helper compares two byte slices with unaligned little-endian 64/32/16-bit
loads and `@ctz` on the differing word.  The model below is the source branch
tree over `List UInt8` slices: the same block widths, the same overlapping
tail blocks for short slices, the same aligned block loop and byte tail, and a
`zigCtz` model of `@ctz` as the least set bit of the word.  The theorem
`sliceLessThan_source_eq_lexLT` proves that this source model is exactly the
byte-wise lexicographic order on `UInt8` lists.  The little-endian word loads
are modeled by `loadLE` and the `@ctz`/shift index by `wordDiffIndex`; no
theorem premise is assumed.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Init.Data.Nat.Bitwise

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-- Exact text of `sliceLessThan`
(`python/src/zigolean_dumps.zig:986-1054`),
sha256 `69f329ce6875a4e37a0d1185f40932ade15d97586d621ef977507dae1533ddbf`. -/
def sliceLessThanSourceText : String :=
  "pub inline fn sliceLessThan(a: []const u8, b: []const u8) bool {\n" ++
  "    const n = @min(a.len, b.len);\n" ++
  "    if (n >= 8) {\n" ++
  "        const x0 = @as(*align(1) const u64, @ptrCast(a.ptr)).*;\n" ++
  "        const y0 = @as(*align(1) const u64, @ptrCast(b.ptr)).*;\n" ++
  "        if (x0 != y0) {\n" ++
  "            const index = @as(usize, @ctz(x0 ^ y0)) >> 3;\n" ++
  "            return a[index] < b[index];\n" ++
  "        }\n" ++
  "        if (n > 8 and n <= 16) {\n" ++
  "            const x1 = @as(*align(1) const u64, @ptrCast(a.ptr + n - 8)).*;\n" ++
  "            const y1 = @as(*align(1) const u64, @ptrCast(b.ptr + n - 8)).*;\n" ++
  "            if (x1 != y1) {\n" ++
  "                const index = n - 8 + (@as(usize, @ctz(x1 ^ y1)) >> 3);\n" ++
  "                return a[index] < b[index];\n" ++
  "            }\n" ++
  "            return a.len < b.len;\n" ++
  "        }\n" ++
  "        var i: usize = 8;\n" ++
  "        while (i + 8 <= n) : (i += 8) {\n" ++
  "            const x = @as(*align(1) const u64, @ptrCast(a.ptr + i)).*;\n" ++
  "            const y = @as(*align(1) const u64, @ptrCast(b.ptr + i)).*;\n" ++
  "            if (x != y) {\n" ++
  "                const index = i + (@as(usize, @ctz(x ^ y)) >> 3);\n" ++
  "                return a[index] < b[index];\n" ++
  "            }\n" ++
  "        }\n" ++
  "        while (i < n) : (i += 1) {\n" ++
  "            if (a[i] != b[i]) return a[i] < b[i];\n" ++
  "        }\n" ++
  "        return a.len < b.len;\n" ++
  "    }\n" ++
  "    if (n >= 4) {\n" ++
  "        const x = @as(*align(1) const u32, @ptrCast(a.ptr)).*;\n" ++
  "        const y = @as(*align(1) const u32, @ptrCast(b.ptr)).*;\n" ++
  "        if (x != y) {\n" ++
  "            const index = @as(usize, @ctz(x ^ y)) >> 3;\n" ++
  "            return a[index] < b[index];\n" ++
  "        }\n" ++
  "        if (n > 4) {\n" ++
  "            const x1 = @as(*align(1) const u32, @ptrCast(a.ptr + n - 4)).*;\n" ++
  "            const y1 = @as(*align(1) const u32, @ptrCast(b.ptr + n - 4)).*;\n" ++
  "            if (x1 != y1) {\n" ++
  "                const index = n - 4 + (@as(usize, @ctz(x1 ^ y1)) >> 3);\n" ++
  "                return a[index] < b[index];\n" ++
  "            }\n" ++
  "        }\n" ++
  "        return a.len < b.len;\n" ++
  "    }\n" ++
  "    if (n >= 2) {\n" ++
  "        const x = @as(*align(1) const u16, @ptrCast(a.ptr)).*;\n" ++
  "        const y = @as(*align(1) const u16, @ptrCast(b.ptr)).*;\n" ++
  "        if (x != y) {\n" ++
  "            const index = @as(usize, @ctz(@as(u32, x ^ y))) >> 3;\n" ++
  "            return a[index] < b[index];\n" ++
  "        }\n" ++
  "        if (n > 2) {\n" ++
  "            const x1 = @as(*align(1) const u16, @ptrCast(a.ptr + n - 2)).*;\n" ++
  "            const y1 = @as(*align(1) const u16, @ptrCast(b.ptr + n - 2)).*;\n" ++
  "            if (x1 != y1) {\n" ++
  "                const index = n - 2 + (@as(usize, @ctz(@as(u32, x1 ^ y1))) >> 3);\n" ++
  "                return a[index] < b[index];\n" ++
  "            }\n" ++
  "        }\n" ++
  "        return a.len < b.len;\n" ++
  "    }\n" ++
  "    if (n == 1 and a[0] != b[0]) return a[0] < b[0];\n" ++
  "    return a.len < b.len;\n" ++
  "}\n"

def sliceLessThanSha256 : String :=
  "69f329ce6875a4e37a0d1185f40932ade15d97586d621ef977507dae1533ddbf"

theorem sliceLessThan_pin_shape : sliceLessThanSha256.length = 64 := by decide

/-! ## Lexicographic byte order -/

/-- The byte at index `i` of a slice list, with the source's out-of-range
model default (never reached by the in-bounds comparisons below). -/
def sliceByte (l : List UInt8) (i : Nat) : UInt8 := l.getD i 0

/-- The source's `a[index] < b[index]` comparison as a Bool. -/
def sliceByteLT (x y : UInt8) : Bool := decide (x < y)

theorem uint8_lt_of_not_lt_ne {x y : UInt8} (hlt : ¬ x < y) (hne : x ≠ y) :
    y < x := by
  rw [UInt8.lt_iff_toNat_lt] at hlt ⊢
  have hne' : x.toNat ≠ y.toNat := by
    intro h; exact hne (UInt8.toNat_inj.mp h)
  omega

theorem uint8_not_lt_self (x : UInt8) : ¬ x < x := by
  rw [UInt8.lt_iff_toNat_lt]
  exact Nat.lt_irrefl _

/-- Byte-wise lexicographic strict order on `UInt8` lists. -/
def sliceLexLT : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x < y then true
      else if y < x then false
      else sliceLexLT xs ys

/-- A list agrees with another on the first `k` bytes. -/
def SlicePrefixEq (a b : List UInt8) (k : Nat) : Prop :=
  ∀ i < k, a.getD i 0 = b.getD i 0

theorem sliceLexLT_eq_of_firstDiff {a b : List UInt8} {k : Nat}
    (hk : k < a.length) (hk' : k < b.length)
    (hpre : SlicePrefixEq a b k)
    (hne : a.getD k 0 ≠ b.getD k 0) :
    sliceLexLT a b = sliceByteLT (a.getD k 0) (b.getD k 0) := by
  unfold sliceByteLT
  induction k generalizing a b with
  | zero =>
      cases a with
      | nil => simp at hk
      | cons x xs =>
        cases b with
        | nil => simp at hk'
        | cons y ys =>
          have hxy : x ≠ y := by simpa using hne
          simp only [sliceLexLT]
          by_cases hlt : x < y
          · simp [hlt]
          · have hyx : y < x := uint8_lt_of_not_lt_ne hlt hxy
            simp [hlt, hyx]
  | succ k ih =>
      cases a with
      | nil => simp at hk
      | cons x xs =>
        cases b with
        | nil => simp at hk'
        | cons y ys =>
          have h0 : x = y := by
            have := hpre 0 (by omega)
            simpa using this
          have hxy : ¬ (x < y) := by rw [h0]; exact uint8_not_lt_self _
          have hyx : ¬ (y < x) := by rw [h0]; exact uint8_not_lt_self _
          simp only [sliceLexLT, if_neg hxy, if_neg hyx]
          have hbounds : k < xs.length := by simpa using hk
          have hbounds' : k < ys.length := by simpa using hk'
          have hpre' : SlicePrefixEq xs ys k := by
            intro i hi
            have := hpre (i + 1) (by omega)
            simpa using this
          have hne' : xs.getD k 0 ≠ ys.getD k 0 := by simpa using hne
          simpa using ih hbounds hbounds' hpre' hne'

theorem sliceLexLT_eq_length_of_prefix {a b : List UInt8}
    (h : ∀ i, i < a.length → i < b.length → a.getD i 0 = b.getD i 0) :
    sliceLexLT a b = decide (a.length < b.length) := by
  induction a generalizing b with
  | nil =>
      cases b <;> simp [sliceLexLT]
  | cons x xs ih =>
      cases b with
      | nil => simp [sliceLexLT]
      | cons y ys =>
        have h0 : x = y := by
          have := h 0 (by simp) (by simp)
          simpa using this
        have hxy : ¬ (x < y) := by rw [h0]; exact uint8_not_lt_self _
        have hyx : ¬ (y < x) := by rw [h0]; exact uint8_not_lt_self _
        simp only [sliceLexLT, if_neg hxy, if_neg hyx]
        have h' : ∀ i, i < xs.length → i < ys.length →
            xs.getD i 0 = ys.getD i 0 := by
          intro i hi hi'
          have := h (i + 1) (by simp [hi]) (by simp [hi'])
          simpa using this
        simpa using ih h'

/-! ## Little-endian word loads -/

/-- Read `w` little-endian bytes starting at `off` as a natural number. -/
def loadLE (l : List UInt8) (off : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => (l.getD off 0).toNat + 256 * loadLE l (off + 1) w

theorem loadLE_mod_256 (l : List UInt8) (off w : Nat) :
    loadLE l off (w + 1) % 256 = (l.getD off 0).toNat := by
  simp only [loadLE]
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (l.getD off 0).toNat_lt

theorem loadLE_div_256 (l : List UInt8) (off w : Nat) :
    loadLE l off (w + 1) / 256 = loadLE l (off + 1) w := by
  simp only [loadLE]
  rw [Nat.add_mul_div_left (l.getD off 0).toNat (loadLE l (off + 1) w)
    (by decide : 0 < 256)]
  rw [Nat.div_eq_of_lt (l.getD off 0).toNat_lt]
  simp

theorem loadLE_lt (l : List UInt8) (off w : Nat) :
    loadLE l off w < 256 ^ w := by
  induction w generalizing off with
  | zero => simp [loadLE]
  | succ w ih =>
      simp only [loadLE, Nat.pow_succ]
      have hb := (l.getD off 0).toNat_lt
      have hr := ih (off + 1)
      rw [Nat.mul_comm (256 ^ w) 256]
      calc (l.getD off 0).toNat + 256 * loadLE l (off + 1) w
          < 256 + 256 * loadLE l (off + 1) w := by omega
        _ = 256 * (loadLE l (off + 1) w + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ 256 * 256 ^ w :=
            Nat.mul_le_mul_left 256 (by omega)

theorem loadLE_eq_iff_prefix (a b : List UInt8) (off w : Nat) :
    loadLE a off w = loadLE b off w ↔
      ∀ j < w, a.getD (off + j) 0 = b.getD (off + j) 0 := by
  induction w generalizing off with
  | zero => simp [loadLE]
  | succ w ih =>
      constructor
      · intro heq j hj
        by_cases hj0 : j = 0
        · subst hj0
          simp only [Nat.add_zero]
          have hm := congrArg (fun x => x % 256) heq
          exact UInt8.toNat_inj.mp (by simpa [loadLE_mod_256] using hm)
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          have hdiv := congrArg (fun x => x / 256) heq
          simp only [loadLE_div_256] at hdiv
          have := (ih (off + 1)).mp hdiv j' (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
      · intro hpre
        have hd : loadLE a off (w + 1) / 256 =
            loadLE b off (w + 1) / 256 := by
          rw [loadLE_div_256, loadLE_div_256]
          apply (ih (off + 1)).mpr
          intro j hj
          have := hpre (j + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        have hm : loadLE a off (w + 1) % 256 =
            loadLE b off (w + 1) % 256 := by
          rw [loadLE_mod_256, loadLE_mod_256]
          have := hpre 0 (by omega)
          exact congrArg UInt8.toNat (by simpa using this)
        calc loadLE a off (w + 1)
            = 256 * (loadLE a off (w + 1) / 256) +
                loadLE a off (w + 1) % 256 := (Nat.div_add_mod _ _).symm
          _ = 256 * (loadLE b off (w + 1) / 256) +
                loadLE b off (w + 1) % 256 := by rw [hd, hm]
          _ = loadLE b off (w + 1) := Nat.div_add_mod _ _

/-! ## A model of `@ctz` -/

/-- The source `@ctz` scan over at most `fuel` bit positions starting at `i`. -/
def ctzFrom (z : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
      if z.testBit i then some i else ctzFrom z fuel (i + 1)

/-- The least set bit of a 64-bit word, as `@ctz` on little-endian bits; the
default `0` is only used if no bit is set, which the source never queries
because the comparison is guarded by `x != y`. -/
def zigCtz (z : Nat) : Nat := (ctzFrom z 64 0).getD 0

theorem ctzFrom_spec {z i fuel k : Nat}
    (h : ctzFrom z fuel i = some k) :
    i ≤ k ∧ k < i + fuel ∧ z.testBit k = true ∧
      ∀ j, i ≤ j → j < k → z.testBit j = false := by
  induction fuel generalizing i with
  | zero => simp [ctzFrom] at h
  | succ fuel ih =>
      unfold ctzFrom at h
      by_cases hb : z.testBit i = true
      · simp only [hb, if_true, Option.some.injEq] at h
        subst h
        refine ⟨by omega, by omega, hb, ?_⟩
        intro j hj1 hj2
        omega
      · have hbf : z.testBit i = false := by
          cases hh : z.testBit i <;> simp_all
        simp only [hbf, Bool.false_eq_true, if_false] at h
        obtain ⟨hk1, hk2, hkt, hprev⟩ := ih h
        refine ⟨by omega, by omega, hkt, ?_⟩
        intro j hj1 hj2
        by_cases hji : j = i
        · subst hji; exact hbf
        · exact hprev j (by omega) hj2

theorem ctzFrom_some_of_exists {z i fuel : Nat}
    (h : ∃ j, i ≤ j ∧ j < i + fuel ∧ z.testBit j = true) :
    ∃ k, ctzFrom z fuel i = some k := by
  induction fuel generalizing i with
  | zero =>
      obtain ⟨j, hj1, hj2, _⟩ := h
      omega
  | succ fuel ih =>
      unfold ctzFrom
      by_cases hb : z.testBit i = true
      · simp only [hb, if_true]; exact ⟨i, rfl⟩
      · have hbf : z.testBit i = false := by
          cases hh : z.testBit i <;> simp_all
        simp only [hbf, Bool.false_eq_true, if_false]
        obtain ⟨j, hj1, hj2, hjt⟩ := h
        have hji : j ≠ i := by
          intro hjeq
          subst hjeq
          simp [hbf] at hjt
        apply ih (i := i + 1)
        have hj2' : j < (i + 1) + fuel := by
          rw [show i + (fuel + 1) = (i + 1) + fuel by omega] at hj2
          exact hj2
        exact ⟨j, by omega, hj2', hjt⟩

theorem zigCtz_spec {z : Nat} (hz : z ≠ 0) (hlt : z < 2 ^ 64) :
    z.testBit (zigCtz z) = true ∧
      ∀ j < zigCtz z, z.testBit j = false := by
  obtain ⟨j0, hj0⟩ := Nat.exists_testBit_of_ne_zero hz
  have hjlt : j0 < 64 := by
    apply Classical.byContradiction
    intro hge
    have h2 : z < 2 ^ j0 :=
      Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
    have hfalse := Nat.testBit_lt_two_pow h2
    simp_all
  have hex : ∃ k, ctzFrom z 64 0 = some k :=
    ctzFrom_some_of_exists ⟨j0, by omega, by omega, hj0⟩
  obtain ⟨k, hk⟩ := hex
  have hspec := ctzFrom_spec hk
  unfold zigCtz
  rw [hk]
  simp only [Option.getD_some]
  exact ⟨hspec.2.2.1, fun j hj => hspec.2.2.2 j (by omega) hj⟩

theorem xor_eq_zero_iff (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have ht := congrArg (fun z => z.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at ht
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  · intro h
    subst h
    exact Nat.xor_self x

theorem pow256_eq (w : Nat) : (256 : Nat) ^ w = 2 ^ (8 * w) := by
  induction w with
  | zero => simp
  | succ w ih =>
      rw [Nat.pow_succ, ih]
      have h256 : (256 : Nat) = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_add]
      congr 1

theorem byte_ne_testBit {x y : UInt8} (h : x ≠ y) :
    ∃ r < 8, x.toNat.testBit r ≠ y.toNat.testBit r := by
  apply Classical.byContradiction
  intro hnone
  have hall : ∀ r < 8, x.toNat.testBit r = y.toNat.testBit r := by
    intro r hr
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨r, hr, hne⟩
  apply h
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · exact hall i hi
  · have hxlt : x.toNat < 2 ^ i := by
      have hx := x.toNat_lt
      have h2 : (2 : Nat) ^ 8 ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h256 : (2 : Nat) ^ 8 = 256 := by decide
      omega
    have hylt : y.toNat < 2 ^ i := by
      have hy := y.toNat_lt
      have h2 : (2 : Nat) ^ 8 ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h256 : (2 : Nat) ^ 8 = 256 := by decide
      omega
    rw [Nat.testBit_lt_two_pow hxlt, Nat.testBit_lt_two_pow hylt]

/-! ## Bit coordinates inside a little-endian word -/

theorem testBit_loadLE (l : List UInt8) (off w k r : Nat)
    (hk : k < w) (hr : r < 8) :
    (loadLE l off w).testBit (8 * k + r) =
      (l.getD (off + k) 0).toNat.testBit r := by
  induction k generalizing off w with
  | zero =>
      cases w with
      | zero => omega
      | succ w =>
          have hb : (l.getD off 0).toNat < 2 ^ 8 := by
            have := (l.getD off 0).toNat_lt
            simpa using this
          simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
          change ((l.getD off 0).toNat + 256 * loadLE l (off + 1) w).testBit r = _
          have h256 : (256 : Nat) = 2 ^ 8 := by decide
          rw [h256, Nat.add_comm]
          rw [Nat.testBit_two_pow_mul_add (loadLE l (off + 1) w) hb r, if_pos hr]
  | succ k ih =>
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      have hidx : 8 * (k + 1) + r = (8 * k + r) + 8 := by omega
      rw [hidx, Nat.testBit_add]
      have hdiv : loadLE l off (w' + 1) / 2 ^ 8 = loadLE l (off + 1) w' := by
        rw [show (2 : Nat) ^ 8 = 256 by decide]
        exact loadLE_div_256 l off w'
      rw [hdiv]
      have hk' : k < w' := by omega
      have hih := ih (off := off + 1) (w := w') hk'
      have hidx2 : off + (k + 1) = off + 1 + k := by omega
      rw [hidx2]
      exact hih

/-! ## Word difference index -/

/-- The source index from a differing little-endian word of `w` bytes at
offset `off`: `@ctz(x ^ y) >> 3` added to `off`. -/
def wordDiffIndex (a b : List UInt8) (off w : Nat) : Nat :=
  off + zigCtz (loadLE a off w ^^^ loadLE b off w) / 8

theorem wordDiffIndex_spec {a b : List UInt8} {off w : Nat} (hw : w ≤ 8)
    (hx : loadLE a off w ≠ loadLE b off w) :
    let idx := wordDiffIndex a b off w
    off ≤ idx ∧ idx < off + w ∧
      (∀ j, off ≤ j → j < idx → a.getD j 0 = b.getD j 0) ∧
      a.getD idx 0 ≠ b.getD idx 0 := by
  let x := loadLE a off w
  let y := loadLE b off w
  let z := x ^^^ y
  have hne_xy : x ≠ y := hx
  have hz : z ≠ 0 := by
    intro h
    exact hne_xy ((xor_eq_zero_iff x y).mp h)
  have hxlt : x < 2 ^ (8 * w) := by
    have := loadLE_lt a off w
    rw [pow256_eq w] at this
    exact this
  have hylt : y < 2 ^ (8 * w) := by
    have := loadLE_lt b off w
    rw [pow256_eq w] at this
    exact this
  have hzlt : z < 2 ^ (8 * w) := Nat.xor_lt_two_pow hxlt hylt
  have hz64 : z < 2 ^ 64 := by
    have hp : 2 ^ (8 * w) ≤ 2 ^ 64 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le hzlt hp
  have hspec := zigCtz_spec hz hz64
  let i := zigCtz z
  have hi_lt : i < 8 * w := by
    apply Classical.byContradiction
    intro hge
    have hle : 8 * w ≤ i := by omega
    have hlt : z < 2 ^ i :=
      Nat.lt_of_lt_of_le hzlt (Nat.pow_le_pow_right (by decide) hle)
    have hfalse := Nat.testBit_lt_two_pow hlt
    have htrue : z.testBit i = true := hspec.1
    simp [hfalse] at htrue
  let k := i / 8
  let r := i % 8
  have hieq : i = 8 * k + r := by
    dsimp only [k, r]
    exact (Nat.div_add_mod i 8).symm
  have hk_lt : k < w := by omega
  have hr_lt : r < 8 := Nat.mod_lt _ (by decide)
  have hxor_bit : z.testBit (8 * k + r) = true := by
    rw [← hieq]
    exact hspec.1
  have hnebit : x.testBit (8 * k + r) ≠ y.testBit (8 * k + r) := by
    intro heq
    rw [show z = x ^^^ y from rfl, Nat.testBit_xor, heq] at hxor_bit
    simp at hxor_bit
  have hnebyte : a.getD (off + k) 0 ≠ b.getD (off + k) 0 := by
    intro heqb
    apply hnebit
    have hbits : (a.getD (off + k) 0).toNat.testBit r =
        (b.getD (off + k) 0).toNat.testBit r := by rw [heqb]
    show (loadLE a off w).testBit (8 * k + r) =
      (loadLE b off w).testBit (8 * k + r)
    rw [testBit_loadLE a off w k r hk_lt hr_lt,
      testBit_loadLE b off w k r hk_lt hr_lt, hbits]
  have hpre : ∀ j, off ≤ j → j < off + k →
      a.getD j 0 = b.getD j 0 := by
    intro j hjoff hjlt
    apply Classical.byContradiction
    intro hnebytej
    obtain ⟨r0, hr0, hrb⟩ := byte_ne_testBit hnebytej
    have hjj : j - off < k := by omega
    have hbit_true : z.testBit (8 * (j - off) + r0) = true := by
      have hxa := testBit_loadLE a off w (j - off) r0 (by omega) hr0
      have hyb := testBit_loadLE b off w (j - off) r0 (by omega) hr0
      have hjeq : off + (j - off) = j := by omega
      rw [hjeq] at hxa hyb
      rw [show z = x ^^^ y from rfl, Nat.testBit_xor, hxa, hyb]
      cases hxa' : (a.getD j 0).toNat.testBit r0 <;>
        cases hyb' : (b.getD j 0).toNat.testBit r0 <;> simp_all
    have hidxlt : 8 * (j - off) + r0 < i := by
      have : 8 * (j - off) + r0 < 8 * k := by omega
      omega
    have hfalse := hspec.2 (8 * (j - off) + r0) hidxlt
    simp [hbit_true] at hfalse
  have hidxeq : wordDiffIndex a b off w = off + k := rfl
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro j hjoff hjlt
    rw [hidxeq] at hjlt
    exact hpre j hjoff hjlt
  · rw [hidxeq]
    exact hnebyte

/-! ## Source scan loops -/

/-- The source aligned eight-byte block loop. -/
def scanBlocks (a b : List UInt8) (n : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
      if i + 8 ≤ n then
        if loadLE a i 8 ≠ loadLE b i 8 then
          some (wordDiffIndex a b i 8)
        else scanBlocks a b n fuel (i + 8)
      else none

/-- The source byte-at-a-time tail loop. -/
def byteScan (a b : List UInt8) (n : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
      if i < n then
        if a.getD i 0 ≠ b.getD i 0 then some i
        else byteScan a b n fuel (i + 1)
      else none

/-- The source `sliceLessThan` branch tree over byte lists. -/
def sliceLessThanSource (a b : List UInt8) : Bool :=
  let n := min a.length b.length
  if 8 ≤ n then
    if loadLE a 0 8 ≠ loadLE b 0 8 then
      let idx := wordDiffIndex a b 0 8
      sliceByteLT (sliceByte a idx) (sliceByte b idx)
    else if 8 < n ∧ n ≤ 16 then
      if loadLE a (n - 8) 8 ≠ loadLE b (n - 8) 8 then
        let idx := wordDiffIndex a b (n - 8) 8
        sliceByteLT (sliceByte a idx) (sliceByte b idx)
      else decide (a.length < b.length)
    else
      match scanBlocks a b n ((n - 8) / 8 + 1) 8 with
      | some idx => sliceByteLT (sliceByte a idx) (sliceByte b idx)
      | none =>
          match byteScan a b n (n - (8 * (n / 8))) (8 * (n / 8)) with
          | some idx => sliceByteLT (sliceByte a idx) (sliceByte b idx)
          | none => decide (a.length < b.length)
  else if 4 ≤ n then
    if loadLE a 0 4 ≠ loadLE b 0 4 then
      let idx := wordDiffIndex a b 0 4
      sliceByteLT (sliceByte a idx) (sliceByte b idx)
    else if 4 < n then
      if loadLE a (n - 4) 4 ≠ loadLE b (n - 4) 4 then
        let idx := wordDiffIndex a b (n - 4) 4
        sliceByteLT (sliceByte a idx) (sliceByte b idx)
      else decide (a.length < b.length)
    else decide (a.length < b.length)
  else if 2 ≤ n then
    if loadLE a 0 2 ≠ loadLE b 0 2 then
      let idx := wordDiffIndex a b 0 2
      sliceByteLT (sliceByte a idx) (sliceByte b idx)
    else if 2 < n then
      if loadLE a (n - 2) 2 ≠ loadLE b (n - 2) 2 then
        let idx := wordDiffIndex a b (n - 2) 2
        sliceByteLT (sliceByte a idx) (sliceByte b idx)
      else decide (a.length < b.length)
    else decide (a.length < b.length)
  else if n = 1 ∧ sliceByte a 0 ≠ sliceByte b 0 then
    sliceByteLT (sliceByte a 0) (sliceByte b 0)
  else decide (a.length < b.length)

/-! ## Correctness of the scan loops -/

private theorem scanBlocks_aux_spec (a b : List UInt8) (n : Nat) :
    ∀ fuel i, fuel = (n - i) / 8 + 1 → i ≤ n →
      (match scanBlocks a b n fuel i with
       | some idx => i ≤ idx ∧ idx < i + 8 * ((n - i) / 8) ∧
          (∀ j, i ≤ j → j < idx → a.getD j 0 = b.getD j 0) ∧
          a.getD idx 0 ≠ b.getD idx 0
       | none => ∀ j, i ≤ j → j < i + 8 * ((n - i) / 8) →
          a.getD j 0 = b.getD j 0) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hfuel hi
      omega
  | succ f ih =>
      intro i hfuel hi
      have hf : f = (n - i) / 8 := by omega
      have hstep : scanBlocks a b n (f + 1) i =
          (if i + 8 ≤ n then
            (if loadLE a i 8 ≠ loadLE b i 8 then
              some (wordDiffIndex a b i 8)
            else scanBlocks a b n f (i + 8))
          else none) := rfl
      rw [hstep]
      by_cases hcond : i + 8 ≤ n
      · rw [if_pos hcond]
        have hkpos : 1 ≤ (n - i) / 8 := by
          have hsub : 8 ≤ n - i := by omega
          exact Nat.div_pos hsub (by decide)
        by_cases hdiff : loadLE a i 8 ≠ loadLE b i 8
        · rw [if_pos hdiff]
          have hspec := wordDiffIndex_spec (a := a) (b := b) (off := i)
            (w := 8) (by decide) hdiff
          dsimp only at hspec
          obtain ⟨h1, h2, hpre, hne⟩ := hspec
          refine ⟨h1, ?_, hpre, hne⟩
          have hmul : 8 ≤ 8 * ((n - i) / 8) :=
            Nat.mul_le_mul_left 8 hkpos
          omega
        · have heq : loadLE a i 8 = loadLE b i 8 :=
            Classical.byContradiction hdiff
          rw [if_neg hdiff]
          have hblock : ∀ j, i ≤ j → j < i + 8 →
              a.getD j 0 = b.getD j 0 := by
            intro j hj1 hj2
            have h := (loadLE_eq_iff_prefix a b i 8).mp heq (j - i) (by omega)
            have hjeq : i + (j - i) = j := by omega
            simpa [hjeq] using h
          have hrel : 8 * ((n - i) / 8) =
              8 * ((n - (i + 8)) / 8) + 8 := by
            have hq : (n - i) / 8 = (n - (i + 8)) / 8 + 1 := by
              have hsub : 8 ≤ n - i := by omega
              have hdiv := Nat.div_eq_sub_div (by decide : 0 < 8) hsub
              have hsubeq : n - i - 8 = n - (i + 8) := by omega
              rw [hsubeq] at hdiv
              omega
            rw [hq, Nat.mul_add, Nat.mul_one]
          have hrecfuel : f = (n - (i + 8)) / 8 + 1 := by
            rw [hf]
            have hq : (n - i) / 8 = (n - (i + 8)) / 8 + 1 := by
              have hsub : 8 ≤ n - i := by omega
              have hdiv := Nat.div_eq_sub_div (by decide : 0 < 8) hsub
              have hsubeq : n - i - 8 = n - (i + 8) := by omega
              rw [hsubeq] at hdiv
              exact hdiv
            exact hq
          have hrec := ih (i + 8) hrecfuel (by omega)
          cases hres : scanBlocks a b n f (i + 8) with
          | none =>
              have hrec' := hrec
              rw [hres] at hrec'
              intro j hj1 hj2
              by_cases hj8 : j < i + 8
              · exact hblock j hj1 hj8
              · have hj2' : j < (i + 8) + 8 * ((n - (i + 8)) / 8) :=
                  by omega
                exact hrec' j (by omega) hj2'
          | some idx =>
              have hrec' := hrec
              rw [hres] at hrec'
              obtain ⟨h1, h2, hpre, hne⟩ := hrec'
              refine ⟨by omega, ?_, ?_, hne⟩
              · omega
              · intro j hj1 hj2
                by_cases hj8 : j < i + 8
                · exact hblock j hj1 hj8
                · exact hpre j (by omega) hj2
      · rw [if_neg hcond]
        have hlt : n - i < 8 := by omega
        have h0 : (n - i) / 8 = 0 := Nat.div_eq_of_lt hlt
        intro j hj1 hj2
        omega

private theorem byteScan_spec (a b : List UInt8) (n : Nat) :
    ∀ fuel i, fuel = n - i → i ≤ n →
      (match byteScan a b n fuel i with
       | some idx => i ≤ idx ∧ idx < n ∧
          (∀ j, i ≤ j → j < idx → a.getD j 0 = b.getD j 0) ∧
          a.getD idx 0 ≠ b.getD idx 0
       | none => ∀ j, i ≤ j → j < n → a.getD j 0 = b.getD j 0) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i hfuel hi
      have hstep : byteScan a b n 0 i = none := rfl
      rw [hstep]
      intro j hj1 hj2
      omega
  | succ f ih =>
      intro i hfuel hi
      have hstep : byteScan a b n (f + 1) i =
          (if i < n then
            (if a.getD i 0 ≠ b.getD i 0 then some i
             else byteScan a b n f (i + 1))
          else none) := rfl
      rw [hstep]
      by_cases hlt : i < n
      · rw [if_pos hlt]
        by_cases hdiff : a.getD i 0 ≠ b.getD i 0
        · rw [if_pos hdiff]
          refine ⟨by omega, hlt, ?_, hdiff⟩
          intro j hj1 hj2
          omega
        · have heq : a.getD i 0 = b.getD i 0 :=
            Classical.byContradiction hdiff
          rw [if_neg hdiff]
          have hfuel' : f = n - (i + 1) := by omega
          have hrec := ih (i + 1) hfuel' (by omega)
          cases hres : byteScan a b n f (i + 1) with
          | none =>
              have hrec' := hrec
              rw [hres] at hrec'
              intro j hj1 hj2
              by_cases hji : j = i
              · subst hji; exact heq
              · exact hrec' j (by omega) hj2
          | some idx =>
              have hrec' := hrec
              rw [hres] at hrec'
              obtain ⟨h1, h2, hpre, hne⟩ := hrec'
              refine ⟨by omega, h2, ?_, hne⟩
              intro j hj1 hj2
              by_cases hji : j = i
              · subst hji; exact heq
              · exact hpre j (by omega) hj2
      · rw [if_neg hlt]
        have hin : i = n := by omega
        subst hin
        intro j hj1 hj2
        omega

private theorem overlap_firstDiff {a b : List UInt8} {w n : Nat}
    (hw : w ≤ 8) (hnw : w < n) (hn2 : n ≤ 2 * w)
    (hfirst : ∀ j < w, a.getD j 0 = b.getD j 0)
    (hdiff : loadLE a (n - w) w ≠ loadLE b (n - w) w) :
    let idx := wordDiffIndex a b (n - w) w
    w ≤ idx ∧ idx < n ∧ SlicePrefixEq a b idx ∧
      a.getD idx 0 ≠ b.getD idx 0 := by
  have hspec := wordDiffIndex_spec (a := a) (b := b) (off := n - w)
    (w := w) hw hdiff
  dsimp only at hspec
  obtain ⟨h1, h2, hpre, hne⟩ := hspec
  have hge : w ≤ wordDiffIndex a b (n - w) w := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : wordDiffIndex a b (n - w) w < w := by omega
    exact hne (hfirst _ hlt')
  have hltn : wordDiffIndex a b (n - w) w < n := by omega
  have hpre' : SlicePrefixEq a b (wordDiffIndex a b (n - w) w) := by
    intro j hj
    by_cases hjw : j < w
    · exact hfirst j hjw
    · exact hpre j (by omega) hj
  exact ⟨hge, hltn, hpre', hne⟩

/-! ## Proof of the source model -/

theorem sliceLessThan_source_eq_lexLT (a b : List UInt8) :
    sliceLessThanSource a b = sliceLexLT a b := by
  unfold sliceLessThanSource
  dsimp only
  generalize hn : min a.length b.length = n
  have hnA : n ≤ a.length := by
    rw [← hn]; exact Nat.min_le_left _ _
  have hnB : n ≤ b.length := by
    rw [← hn]; exact Nat.min_le_right _ _
  have hlex_first : ∀ idx, idx < n → SlicePrefixEq a b idx →
      a.getD idx 0 ≠ b.getD idx 0 →
      sliceByteLT (sliceByte a idx) (sliceByte b idx) = sliceLexLT a b := by
    intro idx hidx hpre hne
    have h1 : idx < a.length := by omega
    have h2 : idx < b.length := by omega
    have h := sliceLexLT_eq_of_firstDiff h1 h2 hpre hne
    simpa [sliceByte, sliceByteLT] using h.symm
  have hlen_all : (∀ j < n, a.getD j 0 = b.getD j 0) →
      decide (a.length < b.length) = sliceLexLT a b := by
    intro h
    have hh := sliceLexLT_eq_length_of_prefix (a := a) (b := b) (by
      intro j hj hj'
      have hjn : j < n := by
        rw [← hn]
        by_cases hle : a.length ≤ b.length
        · rw [Nat.min_eq_left hle]; exact hj
        · have hle' : b.length ≤ a.length := by omega
          rw [Nat.min_eq_right hle']; exact hj'
      exact h j hjn)
    exact hh.symm
  by_cases h8 : 8 ≤ n
  · simp only [if_pos h8]
    by_cases hdiff0 : loadLE a 0 8 ≠ loadLE b 0 8
    · simp only [if_pos hdiff0]
      have hspec := wordDiffIndex_spec (a := a) (b := b) (off := 0)
        (w := 8) (by decide) hdiff0
      dsimp only at hspec
      obtain ⟨h1, h2, hpre, hne⟩ := hspec
      have hpre0 : SlicePrefixEq a b (wordDiffIndex a b 0 8) := by
        intro j hj
        exact hpre j (by omega) hj
      exact hlex_first (wordDiffIndex a b 0 8) (by omega) hpre0 hne
    · have heq0 : loadLE a 0 8 = loadLE b 0 8 :=
        Classical.byContradiction hdiff0
      have hfirst8 : ∀ j < 8, a.getD j 0 = b.getD j 0 := by
        intro j hj
        have := (loadLE_eq_iff_prefix a b 0 8).mp heq0 j hj
        simpa using this
      simp only [if_neg hdiff0]
      by_cases hmid : 8 < n ∧ n ≤ 16
      · simp only [if_pos hmid]
        by_cases hdifft : loadLE a (n - 8) 8 ≠ loadLE b (n - 8) 8
        · simp only [if_pos hdifft]
          have hspec := overlap_firstDiff (a := a) (b := b) (w := 8)
            (n := n) (by decide) hmid.1 hmid.2 hfirst8 hdifft
          dsimp only at hspec
          obtain ⟨h1, h2, hpre, hne⟩ := hspec
          exact hlex_first (wordDiffIndex a b (n - 8) 8) h2 hpre hne
        · have heqt : loadLE a (n - 8) 8 = loadLE b (n - 8) 8 :=
            Classical.byContradiction hdifft
          simp only [if_neg hdifft]
          apply hlen_all
          intro j hj
          by_cases hj8 : j < 8
          · exact hfirst8 j hj8
          · have htail : a.getD (n - 8 + (j - (n - 8))) 0 =
                b.getD (n - 8 + (j - (n - 8))) 0 :=
              (loadLE_eq_iff_prefix a b (n - 8) 8).mp heqt (j - (n - 8))
                (by omega)
            have hjeq : n - 8 + (j - (n - 8)) = j := by omega
            simpa [hjeq] using htail
      · simp only [if_neg hmid]
        have hscan := scanBlocks_aux_spec a b n ((n - 8) / 8 + 1) 8 rfl
          (by omega)
        cases hres : scanBlocks a b n ((n - 8) / 8 + 1) 8 with
        | none =>
            have hscan' := hscan
            rw [hres] at hscan'
            have hblockEnd : 8 * (n / 8) = 8 + 8 * ((n - 8) / 8) := by
              have hsub : 8 ≤ n := by omega
              have hdiv := Nat.div_eq_sub_div (by decide : 0 < 8) hsub
              rw [hdiv]
              rw [Nat.mul_add, Nat.mul_one]
              omega
            have hqle : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
            have hbyte := byteScan_spec a b n (n - 8 * (n / 8))
              (8 * (n / 8)) rfl hqle
            cases hbres : byteScan a b n (n - 8 * (n / 8))
                (8 * (n / 8)) with
            | none =>
                have hbyte' := hbyte
                rw [hbres] at hbyte'
                apply hlen_all
                intro j hj
                by_cases hj8 : j < 8
                · exact hfirst8 j hj8
                · by_cases hjq : j < 8 * (n / 8)
                  · have := hscan' j (by omega) (by omega)
                    exact this
                  · exact hbyte' j (by omega) hj
            | some idx =>
                have hbyte' := hbyte
                rw [hbres] at hbyte'
                obtain ⟨hq1, hidxn, hpreb, hneb⟩ := hbyte'
                have hpre : SlicePrefixEq a b idx := by
                  intro j hj
                  by_cases hj8 : j < 8
                  · exact hfirst8 j hj8
                  · by_cases hjq : j < 8 * (n / 8)
                    · have := hscan' j (by omega) (by omega)
                      exact this
                    · exact hpreb j (by omega) hj
                exact hlex_first idx hidxn hpre hneb
        | some idx =>
            have hscan' := hscan
            rw [hres] at hscan'
            obtain ⟨h81, hidxlt, hpres, hnes⟩ := hscan'
            have hpre : SlicePrefixEq a b idx := by
              intro j hj
              by_cases hj8 : j < 8
              · exact hfirst8 j hj8
              · exact hpres j (by omega) hj
            have hidxn : idx < n := by
              have hblockEnd : 8 * (n / 8) = 8 + 8 * ((n - 8) / 8) := by
                have hsub : 8 ≤ n := by omega
                have hdiv := Nat.div_eq_sub_div (by decide : 0 < 8) hsub
                rw [hdiv]
                rw [Nat.mul_add, Nat.mul_one]
                omega
              have hqle : 8 * (n / 8) ≤ n := Nat.mul_div_le n 8
              omega
            exact hlex_first idx hidxn hpre hnes
  · simp only [if_neg h8]
    by_cases h4 : 4 ≤ n
    · simp only [if_pos h4]
      by_cases hdiff0 : loadLE a 0 4 ≠ loadLE b 0 4
      · simp only [if_pos hdiff0]
        have hspec := wordDiffIndex_spec (a := a) (b := b) (off := 0)
          (w := 4) (by decide) hdiff0
        dsimp only at hspec
        obtain ⟨h1, h2, hpre, hne⟩ := hspec
        have hpre0 : SlicePrefixEq a b (wordDiffIndex a b 0 4) := by
          intro j hj; exact hpre j (by omega) hj
        exact hlex_first (wordDiffIndex a b 0 4) (by omega) hpre0 hne
      · have heq0 : loadLE a 0 4 = loadLE b 0 4 :=
          Classical.byContradiction hdiff0
        have hfirst4 : ∀ j < 4, a.getD j 0 = b.getD j 0 := by
          intro j hj
          have := (loadLE_eq_iff_prefix a b 0 4).mp heq0 j hj
          simpa using this
        simp only [if_neg hdiff0]
        by_cases hmid : 4 < n
        · simp only [if_pos hmid]
          by_cases hdifft : loadLE a (n - 4) 4 ≠ loadLE b (n - 4) 4
          · simp only [if_pos hdifft]
            have hspec := overlap_firstDiff (a := a) (b := b) (w := 4)
              (n := n) (by decide) hmid (by omega) hfirst4 hdifft
            dsimp only at hspec
            obtain ⟨h1, h2, hpre, hne⟩ := hspec
            exact hlex_first (wordDiffIndex a b (n - 4) 4) h2 hpre hne
          · have heqt : loadLE a (n - 4) 4 = loadLE b (n - 4) 4 :=
              Classical.byContradiction hdifft
            simp only [if_neg hdifft]
            apply hlen_all
            intro j hj
            by_cases hj4 : j < 4
            · exact hfirst4 j hj4
            · have htail : a.getD (n - 4 + (j - (n - 4))) 0 =
                  b.getD (n - 4 + (j - (n - 4))) 0 :=
                (loadLE_eq_iff_prefix a b (n - 4) 4).mp heqt (j - (n - 4))
                  (by omega)
              have hjeq : n - 4 + (j - (n - 4)) = j := by omega
              simpa [hjeq] using htail
        · simp only [if_neg hmid]
          apply hlen_all
          intro j hj
          have hn4 : n = 4 := by omega
          exact hfirst4 j (by omega)
    · simp only [if_neg h4]
      by_cases h2 : 2 ≤ n
      · simp only [if_pos h2]
        by_cases hdiff0 : loadLE a 0 2 ≠ loadLE b 0 2
        · simp only [if_pos hdiff0]
          have hspec := wordDiffIndex_spec (a := a) (b := b) (off := 0)
            (w := 2) (by decide) hdiff0
          dsimp only at hspec
          obtain ⟨h1, h2', hpre, hne⟩ := hspec
          have hpre0 : SlicePrefixEq a b (wordDiffIndex a b 0 2) := by
            intro j hj; exact hpre j (by omega) hj
          exact hlex_first (wordDiffIndex a b 0 2) (by omega) hpre0 hne
        · have heq0 : loadLE a 0 2 = loadLE b 0 2 :=
            Classical.byContradiction hdiff0
          have hfirst2 : ∀ j < 2, a.getD j 0 = b.getD j 0 := by
            intro j hj
            have := (loadLE_eq_iff_prefix a b 0 2).mp heq0 j hj
            simpa using this
          simp only [if_neg hdiff0]
          by_cases hmid : 2 < n
          · simp only [if_pos hmid]
            by_cases hdifft : loadLE a (n - 2) 2 ≠ loadLE b (n - 2) 2
            · simp only [if_pos hdifft]
              have hspec := overlap_firstDiff (a := a) (b := b) (w := 2)
                (n := n) (by decide) hmid (by omega) hfirst2 hdifft
              dsimp only at hspec
              obtain ⟨h1, h2', hpre, hne⟩ := hspec
              exact hlex_first (wordDiffIndex a b (n - 2) 2) h2' hpre hne
            · have heqt : loadLE a (n - 2) 2 = loadLE b (n - 2) 2 :=
                Classical.byContradiction hdifft
              simp only [if_neg hdifft]
              apply hlen_all
              intro j hj
              by_cases hj2 : j < 2
              · exact hfirst2 j hj2
              · have htail : a.getD (n - 2 + (j - (n - 2))) 0 =
                    b.getD (n - 2 + (j - (n - 2))) 0 :=
                  (loadLE_eq_iff_prefix a b (n - 2) 2).mp heqt (j - (n - 2))
                    (by omega)
                have hjeq : n - 2 + (j - (n - 2)) = j := by omega
                simpa [hjeq] using htail
          · simp only [if_neg hmid]
            apply hlen_all
            intro j hj
            have hn2 : n = 2 := by omega
            exact hfirst2 j (by omega)
      · simp only [if_neg h2]
        by_cases h1 : n = 1 ∧ sliceByte a 0 ≠ sliceByte b 0
        · simp only [if_pos h1]
          have hne : a.getD 0 0 ≠ b.getD 0 0 := by
            simpa [sliceByte] using h1.2
          have hpre : SlicePrefixEq a b 0 := by
            intro j hj; omega
          have hlex := hlex_first 0 (by omega) hpre hne
          simpa [sliceByte, sliceByteLT] using hlex
        · simp only [if_neg h1]
          apply hlen_all
          intro j hj
          by_cases hn1 : n = 1
          · have hj0 : j = 0 := by omega
            subst hj0
            have heq0 : sliceByte a 0 = sliceByte b 0 := by
              apply Classical.byContradiction
              intro hne
              exact h1 ⟨hn1, hne⟩
            simpa [sliceByte] using heq0
          · omega

#print axioms sliceLessThan_pin_shape
#print axioms sliceLessThan_source_eq_lexLT

end Zjson.Theory.ZigSubset.Encoder
