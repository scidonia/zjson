/-
Source-level denotation for the pinned `writeSpaces` helper in
`python/src/zigolean_dumps.zig:960-982`.

The slice uses three short volatile 16-byte store branches and a final volatile
16-byte block loop.  The model records the exact block offsets, the total
written extent, and the padded overrun: for `count > 0` the source writes
`ceil(count / 16)` blocks of ASCII spaces (`0x20`), covering `[0, extent)` with
`count ≤ extent ≤ count + 15`, so every byte before `count` is a space and at
most 15 bytes past `count` are overwritten by padding.  `count = 0` writes
nothing.  The volatile/vector lowering itself is represented by the 16-byte
block stores; no axiom, `native_decide` or `sorry` is used.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-! ## Pinned source slice -/

/-- Exact text of `writeSpaces`
(`python/src/zigolean_dumps.zig:960-982`),
sha256 `1e2e7ce9f25d690754279288197365a00ac90619ea6f9dc86037773be8ce22d8`. -/
def writeSpacesSourceText : String :=
  "pub inline fn writeSpaces(p: [*]u8, count: usize) void {\n" ++
  "    const V16 = @Vector(16, u8); if (count == 0) return;\n" ++
  "    const spaces: V16 = @splat(' ');\n" ++
  "    if (count <= 16) {\n" ++
  "        @as(*align(1) volatile V16, @ptrCast(p)).* = spaces;\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    if (count <= 32) {\n" ++
  "        @as(*align(1) volatile V16, @ptrCast(p)).* = spaces;\n" ++
  "        @as(*align(1) volatile V16, @ptrCast(p + 16)).* = spaces;\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    if (count <= 48) {\n" ++
  "        @as(*align(1) volatile V16, @ptrCast(p)).* = spaces;\n" ++
  "        @as(*align(1) volatile V16, @ptrCast(p + 16)).* = spaces;\n" ++
  "        @as(*align(1) volatile V16, @ptrCast(p + 32)).* = spaces;\n" ++
  "        return;\n" ++
  "    }\n" ++
  "    var i: usize = 0;\n" ++
  "    while (i < count) : (i += 16) {\n" ++
  "        @as(*align(1) volatile V16, @ptrCast(p + i)).* = spaces;\n" ++
  "    }\n" ++
  "}\n"

def writeSpacesSha256 : String :=
  "1e2e7ce9f25d690754279288197365a00ac90619ea6f9dc86037773be8ce22d8"

theorem writeSpaces_pin_shape :
    writeSpacesSourceText.length > 0 ∧ writeSpacesSha256.length = 64 := by
  constructor
  · unfold writeSpacesSourceText
    simp only [String.length_append]
    have h1 : ("pub inline fn writeSpaces(p: [*]u8, count: usize) void {\n").length > 0 := by decide
    omega
  · decide

/-! ## Exact block-store denotation -/

/-- The source `writeSpaces` stores `ceil(count / 16)` volatile 16-byte blocks. -/
def writeSpacesBlockCount (count : Nat) : Nat := (count + 15) / 16

/-- The byte extent written by `writeSpaces`, including the padding overrun. -/
def writeSpacesExtent (count : Nat) : Nat := 16 * writeSpacesBlockCount count

/-- One volatile 16-byte store of ASCII spaces at relative offset `off`. -/
def storeSpaceBlock (buf : Nat → UInt8) (off : Nat) : Nat → UInt8 :=
  fun k => if off ≤ k ∧ k < off + 16 then 0x20 else buf k

/-- The final loop writes block `i` at offset `i * 16`. -/
def writeSpacesLoopBytes (buf : Nat → UInt8) (count : Nat) : Nat → UInt8 :=
  fun k =>
    if (List.range (writeSpacesBlockCount count)).any
        (fun i => decide (i * 16 ≤ k ∧ k < i * 16 + 16)) then
      0x20
    else
      buf k

/-- Exact source branch order: zero returns, then one, two and three short
volatile block stores, then the 16-byte block loop. -/
def writeSpacesSourceBytes (buf : Nat → UInt8) (count : Nat) : Nat → UInt8 :=
  if count = 0 then
    buf
  else if count ≤ 16 then
    storeSpaceBlock buf 0
  else if count ≤ 32 then
    storeSpaceBlock (storeSpaceBlock buf 0) 16
  else if count ≤ 48 then
    storeSpaceBlock (storeSpaceBlock (storeSpaceBlock buf 0) 16) 32
  else
    writeSpacesLoopBytes buf count

/-- The exact byte extent model: `[0, extent)` is overwritten with spaces and
every byte at or past `extent` is unchanged. -/
def writeSpacesBytes (buf : Nat → UInt8) (count : Nat) : Nat → UInt8 :=
  if count = 0 then buf
  else fun k => if k < writeSpacesExtent count then 0x20 else buf k

/-- The union of all block intervals `[16i, 16i + 16)` for `i < blocks` is
exactly `[0, 16 * blocks)`. -/
theorem range_any_blocks (blocks k : Nat) :
    (List.range blocks).any
        (fun i => decide (i * 16 ≤ k ∧ k < i * 16 + 16)) =
      decide (k < 16 * blocks) := by
  by_cases hk : k < 16 * blocks
  · rw [decide_eq_true hk]
    rw [List.any_eq_true]
    refine ⟨k / 16, ?_, ?_⟩
    · rw [List.mem_range]
      apply Nat.div_lt_of_lt_mul
      simpa [Nat.mul_comm] using hk
    · have hdiv := Nat.div_add_mod k 16
      have hmod : k % 16 < 16 := Nat.mod_lt _ (by decide)
      have hge : (k / 16) * 16 ≤ k := by omega
      have hlt : k < (k / 16) * 16 + 16 := by omega
      exact decide_eq_true ⟨hge, hlt⟩
  · rw [decide_eq_false hk]
    rw [List.any_eq_false]
    intro i hi
    rw [List.mem_range] at hi
    have hle : (i + 1) * 16 ≤ blocks * 16 :=
      Nat.mul_le_mul_right 16 (Nat.succ_le_of_lt hi)
    have hlt : i * 16 + 16 = (i + 1) * 16 := by omega
    intro ht
    have hp : i * 16 ≤ k ∧ k < i * 16 + 16 := of_decide_eq_true ht
    have hle2 : i * 16 + 16 ≤ blocks * 16 := by
      rw [hlt]
      exact hle
    have hmul : blocks * 16 = 16 * blocks := Nat.mul_comm blocks 16
    omega

/-- Composition of the two-block short branch. -/
theorem storeSpaceBlock_0_16 (buf : Nat → UInt8) (k : Nat) :
    storeSpaceBlock (storeSpaceBlock buf 0) 16 k =
      if k < 32 then 0x20 else buf k := by
  unfold storeSpaceBlock
  by_cases h0 : k < 16
  · have h32 : k < 32 := by omega
    have c0 : 0 ≤ k ∧ k < 0 + 16 := by omega
    have c16 : ¬ (16 ≤ k ∧ k < 16 + 16) := by omega
    simp [c0, c16, h0, h32]
  · by_cases h32 : k < 32
    · have c0 : ¬ (0 ≤ k ∧ k < 0 + 16) := by omega
      have c16 : 16 ≤ k ∧ k < 16 + 16 := by omega
      simp [c0, c16, h32]
    · have c0 : ¬ (0 ≤ k ∧ k < 0 + 16) := by omega
      have c16 : ¬ (16 ≤ k ∧ k < 16 + 16) := by omega
      simp [c0, c16, h0, h32]

/-- Composition of the three-block short branch. -/
theorem storeSpaceBlock_0_16_32 (buf : Nat → UInt8) (k : Nat) :
    storeSpaceBlock (storeSpaceBlock (storeSpaceBlock buf 0) 16) 32 k =
      if k < 48 then 0x20 else buf k := by
  have houter : storeSpaceBlock (storeSpaceBlock (storeSpaceBlock buf 0) 16) 32 k =
      if 32 ≤ k ∧ k < 32 + 16 then 0x20 else
        storeSpaceBlock (storeSpaceBlock buf 0) 16 k := rfl
  rw [houter, storeSpaceBlock_0_16 buf k]
  by_cases h32 : k < 32
  · have c32 : ¬ (32 ≤ k ∧ k < 32 + 16) := by omega
    have h48 : k < 48 := by omega
    simp [c32, h32, h48]
  · by_cases h48 : k < 48
    · have c32 : 32 ≤ k ∧ k < 32 + 16 := by omega
      simp [c32, h32, h48]
    · have c32 : ¬ (32 ≤ k ∧ k < 32 + 16) := by omega
      simp [c32, h32, h48]

/-- In each short range, the short branches produce exactly the `[0, extent)`
space fill and leave all other bytes unchanged. -/
theorem writeSpacesSourceBytes_eq (buf : Nat → UInt8) (count : Nat) :
    writeSpacesSourceBytes buf count = writeSpacesBytes buf count := by
  unfold writeSpacesSourceBytes writeSpacesBytes
  by_cases h0 : count = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h16 : count ≤ 16
    · rw [if_pos h16]
      have hbc : writeSpacesBlockCount count = 1 := by
        unfold writeSpacesBlockCount; omega
      have hext : writeSpacesExtent count = 16 := by
        unfold writeSpacesExtent; rw [hbc]
      funext k
      rw [hext]
      by_cases hk : k < 16
      · rw [if_pos hk]
        unfold storeSpaceBlock
        rw [if_pos (by omega)]
      · rw [if_neg hk]
        unfold storeSpaceBlock
        rw [if_neg (by omega)]
    · rw [if_neg h16]
      by_cases h32 : count ≤ 32
      · rw [if_pos h32]
        have hbc : writeSpacesBlockCount count = 2 := by
          unfold writeSpacesBlockCount; omega
        have hext : writeSpacesExtent count = 32 := by
          unfold writeSpacesExtent; rw [hbc]
        funext k
        rw [hext]
        exact storeSpaceBlock_0_16 buf k
      · rw [if_neg h32]
        by_cases h48 : count ≤ 48
        · rw [if_pos h48]
          have hbc : writeSpacesBlockCount count = 3 := by
            unfold writeSpacesBlockCount; omega
          have hext : writeSpacesExtent count = 48 := by
            unfold writeSpacesExtent; rw [hbc]
          funext k
          rw [hext]
          exact storeSpaceBlock_0_16_32 buf k
        · rw [if_neg h48]
          funext k
          unfold writeSpacesLoopBytes writeSpacesExtent
          rw [range_any_blocks]
          by_cases hk : k < 16 * writeSpacesBlockCount count
          · simp [hk]
          · simp [hk]

/-- Every byte below `count` is an ASCII space, bytes at or past the written
extent are unchanged, the `[count, extent)` padding is overwritten with spaces,
and the extent is a 16-byte multiple within 15 bytes of `count`. -/
theorem writeSpaces_source_contract (buf : Nat → UInt8) (count : Nat) :
    (∀ k, k < count → writeSpacesSourceBytes buf count k = 0x20) ∧
    (∀ k, writeSpacesExtent count ≤ k → writeSpacesSourceBytes buf count k = buf k) ∧
    (∀ k, count ≤ k → k < writeSpacesExtent count →
      writeSpacesSourceBytes buf count k = 0x20) ∧
    count ≤ writeSpacesExtent count ∧
    writeSpacesExtent count ≤ count + 15 ∧
    writeSpacesExtent count = 16 * writeSpacesBlockCount count := by
  rw [writeSpacesSourceBytes_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro k hk
    unfold writeSpacesBytes
    by_cases h0 : count = 0
    · omega
    · rw [if_neg h0]
      have hbound : count ≤ writeSpacesExtent count := by
        unfold writeSpacesExtent writeSpacesBlockCount
        have hmod : (count + 15) % 16 < 16 := Nat.mod_lt _ (by decide)
        have hdiv := Nat.div_add_mod (count + 15) 16
        have hmul : 16 * ((count + 15) / 16) = (count + 15) - (count + 15) % 16 := by
          omega
        omega
      rw [if_pos (by omega)]
  · intro k hk
    unfold writeSpacesBytes
    by_cases h0 : count = 0
    · rw [if_pos h0]
    · rw [if_neg h0, if_neg (by omega)]
  · intro k hk hlt
    unfold writeSpacesBytes
    by_cases h0 : count = 0
    · rw [if_pos h0]
      rw [h0] at hlt
      have hext0 : writeSpacesExtent 0 = 0 := by decide
      rw [hext0] at hlt
      omega
    · rw [if_neg h0, if_pos hlt]
  · unfold writeSpacesExtent writeSpacesBlockCount
    have hmod : (count + 15) % 16 < 16 := Nat.mod_lt _ (by decide)
    have hdiv := Nat.div_add_mod (count + 15) 16
    have hmul : 16 * ((count + 15) / 16) = (count + 15) - (count + 15) % 16 := by
      omega
    omega
  · unfold writeSpacesExtent writeSpacesBlockCount
    have hmod : (count + 15) % 16 < 16 := Nat.mod_lt _ (by decide)
    have hdiv := Nat.div_add_mod (count + 15) 16
    have hmul : 16 * ((count + 15) / 16) = (count + 15) - (count + 15) % 16 := by
      omega
    omega

/-- A non-vacuity witness: `writeSpaces` at `count = 1` writes one full
sixteen-byte block and overwrites 15 bytes of trailing padding, while at
`count = 0` it is the identity. -/
theorem witness_writeSpaces :
    writeSpacesExtent 0 = 0 ∧ writeSpacesExtent 1 = 16 ∧
      writeSpacesExtent 17 = 32 ∧ writeSpacesExtent 49 = 64 ∧
      writeSpacesSourceBytes (fun _ => 0x2E) 0 0 = 0x2E ∧
      writeSpacesSourceBytes (fun _ => 0x2E) 1 0 = 0x20 ∧
      writeSpacesSourceBytes (fun _ => 0x2E) 1 15 = 0x20 ∧
      writeSpacesSourceBytes (fun _ => 0x2E) 1 16 = 0x2E := by
  decide

#print axioms writeSpaces_pin_shape
#print axioms range_any_blocks
#print axioms storeSpaceBlock_0_16
#print axioms storeSpaceBlock_0_16_32
#print axioms writeSpacesSourceBytes_eq
#print axioms writeSpaces_source_contract
#print axioms witness_writeSpaces

end Zjson.Theory.ZigSubset.Encoder
