/-
Kernel-checked floor-range facts for the concrete `FLOAT64_POW5_TABLE`
computations used by the full and small binary64 backends.
-/
import Zjson.Theory.ZigSubset.Encoder.EncoderFloatRyuApprox
set_option autoImplicit false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1000
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Zjson.Theory.ZigSubset.Encoder

def zigPow5EntryInRange (i : Nat) : Bool :=
  let A := 5 ^ i * 2 ^ 125
  let B := 2 ^ zigPow5Bits i
  let q := A / B
  decide (q ≤ zigPairValue (zigFullComputePow5 i)) &&
  decide (zigPairValue (zigFullComputePow5 i) ≤ q + 1) &&
  decide (q ≤ zigPairValue (zigSmallComputePow5 i)) &&
  decide (zigPairValue (zigSmallComputePow5 i) ≤ q + 1)

theorem zigPow5EntryInRange_all :
  (List.range 326).all zigPow5EntryInRange = true := by decide

private theorem zigPow5EntryInRange_spec {i : Nat} (hi : i < 326) :
  let A := 5 ^ i * 2 ^ 125
  let B := 2 ^ zigPow5Bits i
  let q := A / B
  q ≤ zigPairValue (zigFullComputePow5 i) ∧
  zigPairValue (zigFullComputePow5 i) ≤ q + 1 ∧
  q ≤ zigPairValue (zigSmallComputePow5 i) ∧
  zigPairValue (zigSmallComputePow5 i) ≤ q + 1 := by
  have h := List.all_eq_true.mp zigPow5EntryInRange_all i
    (List.mem_range.mpr hi)
  unfold zigPow5EntryInRange at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

theorem zigFullPow5_floor_le {i : Nat} (hi : i < 326) :
  (5 ^ i * 2 ^ 125) / 2 ^ zigPow5Bits i ≤
    zigPairValue (zigFullComputePow5 i) :=
  (zigPow5EntryInRange_spec hi).1

theorem zigFullPow5_le_succ_floor {i : Nat} (hi : i < 326) :
  zigPairValue (zigFullComputePow5 i) ≤
    (5 ^ i * 2 ^ 125) / 2 ^ zigPow5Bits i + 1 :=
  (zigPow5EntryInRange_spec hi).2.1

theorem zigSmallPow5_floor_le {i : Nat} (hi : i < 326) :
  (5 ^ i * 2 ^ 125) / 2 ^ zigPow5Bits i ≤
    zigPairValue (zigSmallComputePow5 i) :=
  (zigPow5EntryInRange_spec hi).2.2.1

theorem zigSmallPow5_le_succ_floor {i : Nat} (hi : i < 326) :
  zigPairValue (zigSmallComputePow5 i) ≤
    (5 ^ i * 2 ^ 125) / 2 ^ zigPow5Bits i + 1 :=
  (zigPow5EntryInRange_spec hi).2.2.2

end Zjson.Theory.ZigSubset.Encoder
