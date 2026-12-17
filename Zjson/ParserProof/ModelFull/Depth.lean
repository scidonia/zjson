/-
# Full walk model: depth limit, staging, and the fuel bound

The machine's depth counter is compared against the caller's `depthLimit`, the
model's image of the reference parser's `maxDepth`: a `{` or `[` at depth
`depthLimit` is `limOut` (`.limit` with `.depthExceeded` at the opening
position), and only openings below the limit descend.

Three documented defects of the pre-T17 model are pinned here:

* **The fuel was underived.** `base.ep.length + 1` counted one unit per staged
  entry and nothing else. A spine step spends one unit on the value frame and
  one on the loop frame, so the bound is now `2 * (ep.length + 1) + 4`. The
  operand is the staged entry count, not the depth limit: the depth check is
  reached because the fuel dominates the spine, not because the bound counts
  depth. `machineFuel_covers_nesting` is the arithmetic part only; the
  semantic evidence is the witnesses below. A universal spine/fuel-adequacy
  theorem for every covered input is not proved.
* **The root's final entry read fabricated `0` past the staging.** With `epAt`
  defaulting to `0`, the root's end-of-input read at the counted staging of a
  200-byte document returned `0 < n`, so the walk rejected the legal 100-deep
  document as `trailingData 0`. `epAt` now reads the sentinel `n` past the
  array: the root's final read accepts it as end-of-input, which is what
  `deep_100_accepted` pins, while in-machine reads turn it into the existing
  `n ≤ p` rejection (`out_of_bounds_short_staging`). The old fuel already
  accepted this document, so it is a staging witness, not a fuel witness.
* **The depth limit was not exercised at the reference default.** The
  witnesses pin `.limit` with `.depthExceeded` at the 129th opening for the
  counted staging (`129` entries) and the pinned padded staging (`[0..128]`
  then eight `129` sentinels), the outcome `parseBytes` reports as
  `ParseError.depthExceeded`. The fuel red is `old_fuel_129_truncates`: on the
  counted staging the pre-T17 `ep.length + 1` gives 130 units, fewer than the
  257 a 128-level spine needs, and the zero branch returns
  `.invalid .unexpectedByte 0`.
-/
import Zjson.ParserProof.ModelFull.GapTrailing
import LeanLLVM.JSON.Parse

set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.ModelFull

open Zjson.ParserProof.Core

/-! ## The reference limit -/

/-- The reference parser's default nesting limit (128). -/
def referenceMaxDepth : Nat := LeanLLVM.JSON.Limits.default.maxDepth

theorem referenceMaxDepth_eq : referenceMaxDepth = 128 := rfl

/-- The arithmetic part of fuel coverage: for a `d`-deep array document of
`2 * d` bytes under the `n + 8` staging, the bound is at least `2 * d + 2`.
The bound does not mention the depth limit, so this is a statement about the
number, not a proof that the spine consumes exactly two units per level; the
semantic witnesses below are the evidence for the runs. -/
theorem machineFuel_covers_nesting (base : PhaseInput) (d : Nat)
    (_hn : 2 * d ≤ base.n) (_hep : base.n + 8 ≤ base.ep.length) :
    2 * d + 2 ≤ machineFuel base := by
  unfold machineFuel
  omega

/-! ## Staging and witnesses -/

/-- A staging array of `epLen` entry positions `0, 1, ...`. -/
def stagingBase (n lim epLen : Nat) : PhaseInput :=
  { n := n, ep := List.range epLen, xp := [], nxp := 0, depthLimit := lim }

/-- A staging array given explicitly, so a witness can pin the padded shape. -/
def stagingBaseOf (n lim : Nat) (ep : List Nat) : PhaseInput :=
  { n := n, ep := ep, xp := [], nxp := 0, depthLimit := lim }

/-- The pinned padded staging for `n`: the real entry positions, then the eight
sentinel slots filled with `n`. -/
def paddedStaging (n : Nat) : List Nat := List.range n ++ List.replicate 8 n

/-- `d` nested arrays: `d` opens followed by `d` closes. -/
def deepDoc (d : Nat) : List Nat := List.replicate d 0x5B ++ List.replicate d 0x5D

/-- `d` opens and no close: enough for the depth check at `d = 129`. -/
def opensDoc (d : Nat) : List Nat := List.replicate d 0x5B

def docState (doc : List Nat) (cap : Nat) : PhaseState :=
  { doc := doc, win := doc, scratch := [], tape := [], count := 0,
    capacity := cap, anyHi := false, error := none, refusal := none }

private def witnessCfg : WalkConfig :=
  { validateOnly := false, empty := false, policy := false, paddedBase := false, fastNum := false }

/-- A legal 100-deep array document is accepted and emits the 200 records. The
staging is the counted one (`200` entries), so the root's final entry read at
cursor `200` is past the array. With the sentinel `n` that read is
end-of-input and the walk accepts; the pre-T17 `0` default made it
`trailingData 0`. This is the root-final-read witness for the `epAt` change,
not a fuel witness: the old fuel already accepted the document. -/
theorem deep_100_accepted :
    (walkFull { cfg := witnessCfg, base := stagingBase 200 referenceMaxDepth 200 }
      (docState (deepDoc 100) 256)).res = .ok ∧
    (walkFull { cfg := witnessCfg, base := stagingBase 200 referenceMaxDepth 200 }
      (docState (deepDoc 100) 256)).state.tape.length = 200 := by
  refine ⟨?_, ?_⟩ <;> with_unfolding_all rfl

/-- 129 opens at the reference default limit, with the counted staging
(`129` entries): the 129th opening is a limit rejection at its position (128,
zero-based) and only the 128 accepted openings are recorded. -/
theorem over_limit_129 :
    (walkFull { cfg := witnessCfg, base := stagingBase 129 referenceMaxDepth 129 }
      (docState (opensDoc 129) 256)).res = .limit ∧
    (walkFull { cfg := witnessCfg, base := stagingBase 129 referenceMaxDepth 129 }
      (docState (opensDoc 129) 256)).state.error = some ⟨.limit, .depthExceeded, 128⟩ ∧
    (walkFull { cfg := witnessCfg, base := stagingBase 129 referenceMaxDepth 129 }
      (docState (opensDoc 129) 256)).state.tape.length = 128 := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- The same document with the pinned padded staging (`[0..128]` then eight
`129` sentinel slots) reaches the same verdict: the two stagings share the
leading entries the run reads, and the fuel is sufficient to reach the 129th
opening, where the depth check fires before either staging's tail is read. -/
theorem over_limit_129_padded :
    (walkFull { cfg := witnessCfg, base := stagingBaseOf 129 referenceMaxDepth (paddedStaging 129) }
      (docState (opensDoc 129) 256)).res = .limit ∧
    (walkFull { cfg := witnessCfg, base := stagingBaseOf 129 referenceMaxDepth (paddedStaging 129) }
      (docState (opensDoc 129) 256)).state.error = some ⟨.limit, .depthExceeded, 128⟩ ∧
    (walkFull { cfg := witnessCfg, base := stagingBaseOf 129 referenceMaxDepth (paddedStaging 129) }
      (docState (opensDoc 129) 256)).state.tape.length = 128 := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- The staging is one entry short of the reads the document needs: `[[]]` with
staging `[0, 1, 2]`, not the four real positions `[0, 1, 2, 3]`. The inner
array's close leaves the cursor at entry `3`, so the outer after-value reads
`epAt 3`, the sentinel `n = 4`. It is rejected as `expectedComma 4` rather
than fabricating a `0` entry at position 0. -/
theorem out_of_bounds_short_staging :
    (walkFull { cfg := witnessCfg, base := stagingBaseOf 4 referenceMaxDepth [0, 1, 2] }
      (docState [0x5B, 0x5B, 0x5D, 0x5D] 16)).res = .invalid ∧
    (walkFull { cfg := witnessCfg, base := stagingBaseOf 4 referenceMaxDepth [0, 1, 2] }
      (docState [0x5B, 0x5B, 0x5D, 0x5D] 16)).state.error =
      some ⟨.invalid, .expectedComma, 4⟩ := by
  refine ⟨?_, ?_⟩ <;> with_unfolding_all rfl

/-- The pre-T17 fuel on the counted staging: `129 + 1 = 130` units cannot reach
depth 128 (one value frame per open and one loop frame per open give `2 * 128 +
1` units), so the zero-fuel branch returns `.invalid .unexpectedByte 0` instead
of the reference's `.depthExceeded`. This is the fuel red the entry-derived
bound removes; it is stated at the old fuel explicitly because `machineFuel` no
longer produces it. -/
theorem old_fuel_129_truncates :
    (valueAtFull 130
      { base := stagingBase 129 referenceMaxDepth 129, p := 0, depth := 0, k := 1, ip := 1 }
      (docState (opensDoc 129) 256)).res = .invalid ∧
    (valueAtFull 130
      { base := stagingBase 129 referenceMaxDepth 129, p := 0, depth := 0, k := 1, ip := 1 }
      (docState (opensDoc 129) 256)).state.error =
      some ⟨.invalid, .unexpectedByte, 0⟩ := by
  refine ⟨?_, ?_⟩ <;> with_unfolding_all rfl

end Zjson.ParserProof.ModelFull

#print axioms Zjson.ParserProof.ModelFull.referenceMaxDepth_eq
#print axioms Zjson.ParserProof.ModelFull.machineFuel_covers_nesting
#print axioms Zjson.ParserProof.ModelFull.epAt_of_lt
#print axioms Zjson.ParserProof.ModelFull.epAt_of_ge
#print axioms Zjson.ParserProof.ModelFull.deep_100_accepted
#print axioms Zjson.ParserProof.ModelFull.over_limit_129
#print axioms Zjson.ParserProof.ModelFull.over_limit_129_padded
#print axioms Zjson.ParserProof.ModelFull.out_of_bounds_short_staging
#print axioms Zjson.ParserProof.ModelFull.old_fuel_129_truncates
