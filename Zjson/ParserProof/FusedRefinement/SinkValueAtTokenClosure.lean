/-
Source-level closure of the `sink.valueAtToken` slice
(`python/src/zigolean_sink.zig:458-493`).

The certificate is stated over the source-fuel wrapper `sinkValueAtTokenModel`
of `SinkWalkRecursiveClosure`: exact source pin, digest shape, wrapper branch
denotations for every dispatch outcome, immutable-context frame and cursor
monotonicity, source-width domain, sentinel non-exhaustion, callee and walk
well-formedness, and concrete non-vacuity witnesses for every branch.
-/
import Zjson.ParserProof.FusedRefinement.SinkWalkRecursiveClosure

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

/-! ## Exact source pin -/

theorem valueAtToken_source_pin :
    sinkValueAtTokenSha256 =
        "7fa987c629d282b39815e0498987cc035f81f90a5989ac2c5401ea0e1c66ff55" ∧
      (⟨"sink.valueAtToken", "python/src/zigolean_sink.zig", 458, 493,
          sinkValueAtTokenSha256⟩ : SinkWalkSourcePin) ∈
        sinkRecursiveClosureSourcePins := by
  constructor
  · rfl
  · simp [sinkRecursiveClosureSourcePins]

theorem valueAtToken_source_text_nonempty :
    valueAtTokenSinkSourceText.length > 0 := by decide

theorem valueAtToken_source_digest_shape :
    sinkValueAtTokenSha256.length = 64 ∧
      sinkValueAtTokenSha256.toList.all (fun c =>
        decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
          (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66))) = true := by decide

/-! ## Source-fuel wrapper branch denotations -/

private theorem swFuelV_ne_zero (L D k depth : Nat) :
    swFuelV L D k depth ≠ 0 := by
  unfold swFuelV
  split <;> omega

private theorem swFuelObj_pred {L D k depth : Nat} (hd : depth < D) :
    swFuelObj L D k (depth + 1) = swFuelV L D k depth - 1 := by
  unfold swFuelObj swFuelV
  by_cases hk : k < L <;> simp [hk] <;> omega

private theorem swFuelArr_pred {L D k depth : Nat} (hd : depth < D) :
    swFuelArr L D k (depth + 1) = swFuelV L D k depth - 1 := by
  unfold swFuelArr swFuelV
  by_cases hk : k < L <;> simp [hk] <;> omega

theorem valueAtToken_ge_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hp : p ≥ c.n) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedByte,
                err_offset := p }, k, swWalkInvalid) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp

theorem valueAtToken_object_limit {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B)
    (hd : depth ≥ c.depth_lim) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      ({ c with err_result := swWalkLimit,
                err_reason := swReasonDepthExceeded,
                err_offset := p }, k, swWalkLimit) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k
      hge hb hd

theorem valueAtToken_object_begin_fail {σ : Type}
    (ops : SinkOps σ) (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (e : SinkFail)
    (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B) (hd : ¬ depth ≥ c.depth_lim)
    (hob : ops.beginObject c.sink = (σ', .error e)) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      ({ { c with sink := σ' } with sink_error := some e }, k, swWalkFailed) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p
      depth k σ' e hge hb hd hob

theorem valueAtToken_object_loop_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B) (hd : ¬ depth ≥ c.depth_lim)
    (hob : ops.beginObject c.sink = (σ', .ok ()))
    (hloop : sinkObjectLoopModel ops ext gap empty policy L
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r ≠ swWalkOk) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      (c3, k, r) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  have hD : depth < c.depth_lim := by omega
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    have hfuelObj : swFuelObj L c.depth_lim k (depth + 1) = f := by
      have hpred := swFuelObj_pred (L := L) (D := c.depth_lim) (k := k)
        (depth := depth) hD
      omega
    have hloopAux : sinkObjectLoopAux ops ext gap empty policy f
        { c with sink := σ', k := k } (depth + 1) = (c3, r) := by
      simpa [sinkObjectLoopModel, hfuelObj] using hloop
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p
      depth k σ' c3 r hge hb hd hob hloopAux hr

theorem valueAtToken_object_loop_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hb : c.b p = 0x7B) (hd : ¬ depth ≥ c.depth_lim)
    (hob : ops.beginObject c.sink = (σ', .ok ()))
    (hloop : sinkObjectLoopModel ops ext gap empty policy L
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r = swWalkOk) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      (c3, c3.k, swWalkOk) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  have hD : depth < c.depth_lim := by omega
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    have hfuelObj : swFuelObj L c.depth_lim k (depth + 1) = f := by
      have hpred := swFuelObj_pred (L := L) (D := c.depth_lim) (k := k)
        (depth := depth) hD
      omega
    have hloopAux : sinkObjectLoopAux ops ext gap empty policy f
        { c with sink := σ', k := k } (depth + 1) = (c3, r) := by
      simpa [sinkObjectLoopModel, hfuelObj] using hloop
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p
      depth k σ' c3 r hge hb hd hob hloopAux hr

theorem valueAtToken_array_limit {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B)
    (hb : c.b p = 0x5B) (hd : depth ≥ c.depth_lim) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      ({ c with err_result := swWalkLimit,
                err_reason := swReasonDepthExceeded,
                err_offset := p }, k, swWalkLimit) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k
      hge hbr hb hd

theorem valueAtToken_array_begin_fail {σ : Type}
    (ops : SinkOps σ) (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (e : SinkFail)
    (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B) (hb : c.b p = 0x5B)
    (hd : ¬ depth ≥ c.depth_lim)
    (hab : ops.beginArray c.sink = (σ', .error e)) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      ({ { c with sink := σ' } with sink_error := some e }, k, swWalkFailed) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p
      depth k σ' e hge hbr hb hd hab

theorem valueAtToken_array_loop_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B) (hb : c.b p = 0x5B)
    (hd : ¬ depth ≥ c.depth_lim)
    (hab : ops.beginArray c.sink = (σ', .ok ()))
    (hloop : sinkArrayLoopModel ops ext gap empty policy L
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r ≠ swWalkOk) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      (c3, k, r) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  have hD : depth < c.depth_lim := by omega
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    have hfuelArr : swFuelArr L c.depth_lim k (depth + 1) = f := by
      have hpred := swFuelArr_pred (L := L) (D := c.depth_lim) (k := k)
        (depth := depth) hD
      omega
    have hloopAux : sinkArrayLoopAux ops ext gap empty policy f
        { c with sink := σ', k := k } (depth + 1) = (c3, r) := by
      simpa [sinkArrayLoopModel, hfuelArr] using hloop
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p
      depth k σ' c3 r hge hbr hb hd hab hloopAux hr

theorem valueAtToken_array_loop_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (σ' : σ) (c3 : SinkCtx σ) (r : Nat)
    (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B) (hb : c.b p = 0x5B)
    (hd : ¬ depth ≥ c.depth_lim)
    (hab : ops.beginArray c.sink = (σ', .ok ()))
    (hloop : sinkArrayLoopModel ops ext gap empty policy L
      { c with sink := σ', k := k } (depth + 1) = (c3, r))
    (hr : r = swWalkOk) :
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      (c3, c3.k, swWalkOk) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  have hD : depth < c.depth_lim := by omega
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    have hfuelArr : swFuelArr L c.depth_lim k (depth + 1) = f := by
      have hpred := swFuelArr_pred (L := L) (D := c.depth_lim) (k := k)
        (depth := depth) hD
      omega
    have hloopAux : sinkArrayLoopAux ops ext gap empty policy f
        { c with sink := σ', k := k } (depth + 1) = (c3, r) := by
      simpa [sinkArrayLoopModel, hfuelArr] using hloop
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p
      depth k σ' c3 r hge hbr hb hd hab hloopAux hr

theorem valueAtToken_string {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B)
    (hba : c.b p ≠ 0x5B) (hb : c.b p = 0x22) :
    let out := sinkStringValueAtModel ops ext empty policy c p (c.ep k) c.n
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      (out.1, k + 1, out.2) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k
      hge hbr hba hb

theorem valueAtToken_scalar {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ)
    (p depth k : Nat) (hge : ¬ p ≥ c.n) (hbr : c.b p ≠ 0x7B)
    (hba : c.b p ≠ 0x5B) (hbs : c.b p ≠ 0x22) :
    let out := sinkScalarAtModel ops gap c p (c.ep k) k c.n
    sinkValueAtTokenModel ops ext gap empty policy L c p depth k =
      (out.1, k, out.2) := by
  have hpos := swFuelV_ne_zero L c.depth_lim k depth
  cases hf : swFuelV L c.depth_lim k depth with
  | zero => exact absurd hf hpos
  | succ f =>
    simp only [sinkValueAtTokenModel, hf]
    exact sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k
      hge hbr hba hbs

/-! ## Callee branch aliases -/

theorem parseValueAt_eq {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat) :
    sinkParseValueAtAux ops ext gap empty policy f c depth =
      let p := c.ep c.k
      let c0 := { c with k := c.k + 1 }
      let out :=
        sinkValueAtTokenAux ops ext gap empty policy f c0 p depth c0.k
      (swWithK out.1 out.2.1, out.2.2) :=
  by apply sinkParseValueAtAux_eq <;> assumption

theorem objectLoop_first_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : c.ep c.k ≥ c.n) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedByte,
                err_offset := c.ep c.k }, swWalkInvalid) :=
  by apply sinkObjectLoopAux_first_refuse <;> assumption

theorem objectLoop_first_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x7D)
    (hcall : ops.endObject c.sink = (σ', .ok ())) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ { c with sink := σ' } with k := c.k + 1 }, swWalkOk) :=
  by apply sinkObjectLoopAux_first_close_ok <;> assumption

theorem objectLoop_first_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (e : SinkFail) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x7D)
    (hcall : ops.endObject c.sink = (σ', .error e)) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ { c with sink := σ' } with sink_error := some e }, swWalkFailed) :=
  by apply sinkObjectLoopAux_first_close_fail <;> assumption

theorem objectLoop_first_bad_quote {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : ¬ c.ep c.k ≥ c.n) (hcl : c.b (c.ep c.k) ≠ 0x7D)
    (hq : c.b (c.ep c.k) ≠ 0x22) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedByte,
                err_offset := c.ep c.k }, swWalkInvalid) :=
  by apply sinkObjectLoopAux_first_bad_quote <;> assumption

theorem objectLoop_first_key {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : ¬ c.ep c.k ≥ c.n) (hcl : c.b (c.ep c.k) ≠ 0x7D)
    (hq : c.b (c.ep c.k) = 0x22) :
    sinkObjectLoopAux ops ext gap empty policy (f + 1) c depth =
      sinkObjectMemberAux ops ext gap empty policy f c depth (c.k + 1)
        (c.ep c.k) :=
  by apply sinkObjectLoopAux_first_key <;> assumption

theorem objectMember_close_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth k quote : Nat)
    (hclose : c.ep k ≥ c.n) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      ({ c with err_result := swWalkInvalid,
                err_reason := swReasonUnexpectedEnd,
                err_offset := quote }, swWalkInvalid) :=
  by apply sinkObjectMember_close_ge <;> assumption

theorem objectMember_walkBody_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hfail : wb.2 ≠ swWalkOk) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote = wb :=
  by apply sinkObjectMember_walkBody_fail <;> assumption

theorem objectMember_colon_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon : wb.1.ep (k + 1) ≥ wb.1.n) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr wb.1 swWalkInvalid swReasonExpectedColon
        (wb.1.ep (k + 1)), swWalkInvalid) :=
  by apply sinkObjectMember_colon_ge <;> assumption

theorem objectMember_colon_byte {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr wb.1 swWalkInvalid swReasonExpectedColon
        (wb.1.ep (k + 1)), swWalkInvalid) :=
  by apply sinkObjectMember_colon_byte <;> assumption

theorem objectMember_value_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hfail : outV.2.2 ≠ swWalkOk) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (outV.1, outV.2.2) :=
  by apply sinkObjectMember_value_fail <;> assumption

theorem objectMember_after_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter : outV.1.ep outV.2.1 ≥ outV.1.n) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) :=
  by apply sinkObjectMember_after_ge <;> assumption

theorem objectMember_after_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat) (σ' : σ)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x7D)
    (hcall : ops.endObject outV.1.sink = (σ', .ok ())) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithSinkK outV.1 σ' (outV.2.1 + 1), swWalkOk) :=
  by apply sinkObjectMember_after_close_ok <;> assumption

theorem objectMember_after_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat) (σ' : σ) (e : SinkFail)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x7D)
    (hcall : ops.endObject outV.1.sink = (σ', .error e)) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithSinkError outV.1 σ' e, swWalkFailed) :=
  by apply sinkObjectMember_after_close_fail <;> assumption

theorem objectMember_after_bad_comma {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x7D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) ≠ 0x2C) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) :=
  by apply sinkObjectMember_after_bad_comma <;> assumption

theorem objectMember_next_key_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x7D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C)
    (hbad : outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
      outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      (swWithErr outV.1 swWalkInvalid swReasonUnexpectedByte
        (outV.1.ep (outV.2.1 + 1)), swWalkInvalid) :=
  by apply sinkObjectMember_next_key_refuse <;> assumption

theorem objectMember_next_key {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k quote : Nat) (wb : SinkCtx σ × Nat)
    (outV : SinkCtx σ × Nat × Nat)
    (hclose : ¬ c.ep k ≥ c.n)
    (hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb)
    (hwbok : wb.2 = swWalkOk)
    (hcolon_lt : ¬ wb.1.ep (k + 1) ≥ wb.1.n)
    (hcolon_b : wb.1.b (wb.1.ep (k + 1)) = 0x3A)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f wb.1
      (wb.1.ep (k + 2)) depth (k + 3) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x7D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C)
    (hnext_lt : ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n)
    (hnext_q : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22) :
    sinkObjectMemberAux ops ext gap empty policy (f + 1) c depth k quote =
      sinkObjectMemberAux ops ext gap empty policy f outV.1 depth
        (outV.2.1 + 2) (outV.1.ep (outV.2.1 + 1)) :=
  by apply sinkObjectMember_next_key <;> assumption

theorem arrayLoop_first_refuse {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : c.ep c.k ≥ c.n) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      (swWithErr c swWalkInvalid swReasonUnexpectedByte (c.ep c.k),
        swWalkInvalid) :=
  by apply sinkArrayLoopAux_first_refuse <;> assumption

theorem arrayLoop_first_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x5D)
    (hcall : ops.endArray c.sink = (σ', .ok ())) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      (swWithSinkK c σ' (c.k + 1), swWalkOk) :=
  by apply sinkArrayLoopAux_first_close_ok <;> assumption

theorem arrayLoop_first_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (σ' : σ) (e : SinkFail) (hp : ¬ c.ep c.k ≥ c.n)
    (hb : c.b (c.ep c.k) = 0x5D)
    (hcall : ops.endArray c.sink = (σ', .error e)) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      (swWithSinkError c σ' e, swWalkFailed) :=
  by apply sinkArrayLoopAux_first_close_fail <;> assumption

theorem arrayLoop_value {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (hp : ¬ c.ep c.k ≥ c.n) (hb : c.b (c.ep c.k) ≠ 0x5D) :
    sinkArrayLoopAux ops ext gap empty policy (f + 1) c depth =
      sinkArrayStepAux ops ext gap empty policy f c depth c.k :=
  by apply sinkArrayLoopAux_value <;> assumption

theorem arrayStep_value_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hfail : outV.2.2 ≠ swWalkOk) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (outV.1, outV.2.2) :=
  by apply sinkArrayStepAux_value_fail <;> assumption

theorem arrayStep_after_ge {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter : outV.1.ep outV.2.1 ≥ outV.1.n) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) :=
  by apply sinkArrayStepAux_after_ge <;> assumption

theorem arrayStep_after_close_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat) (σ' : σ)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x5D)
    (hcall : ops.endArray outV.1.sink = (σ', .ok ())) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithSinkK outV.1 σ' (outV.2.1 + 1), swWalkOk) :=
  by apply sinkArrayStepAux_after_close_ok <;> assumption

theorem arrayStep_after_close_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat) (σ' : σ) (e : SinkFail)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_b : outV.1.b (outV.1.ep outV.2.1) = 0x5D)
    (hcall : ops.endArray outV.1.sink = (σ', .error e)) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithSinkError outV.1 σ' e, swWalkFailed) :=
  by apply sinkArrayStepAux_after_close_fail <;> assumption

theorem arrayStep_after_bad_comma {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x5D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) ≠ 0x2C) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      (swWithErr outV.1 swWalkInvalid swReasonExpectedComma
        (outV.1.ep outV.2.1), swWalkInvalid) :=
  by apply sinkArrayStepAux_after_bad_comma <;> assumption

theorem arrayStep_next {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ)
    (depth k : Nat) (outV : SinkCtx σ × Nat × Nat)
    (houtV : sinkValueAtTokenAux ops ext gap empty policy f c
      (c.ep k) depth (k + 1) = outV)
    (hvalok : outV.2.2 = swWalkOk)
    (hafter_lt : ¬ outV.1.ep outV.2.1 ≥ outV.1.n)
    (hafter_cl : outV.1.b (outV.1.ep outV.2.1) ≠ 0x5D)
    (hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C) :
    sinkArrayStepAux ops ext gap empty policy (f + 1) c depth k =
      sinkArrayStepAux ops ext gap empty policy f outV.1 depth
        (outV.2.1 + 1) :=
  by apply sinkArrayStepAux_next <;> assumption

theorem walk_parse_fail {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ)
    (c1 : SinkCtx σ) (r : Nat)
    (hparse : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = (c1, r))
    (hfail : r ≠ swWalkOk) :
    sinkWalkAux ops ext gap empty policy f a = (c1, r) :=
  by apply sinkWalk_parse_fail <;> assumption

theorem walk_trailing {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ)
    (c1 : SinkCtx σ)
    (hparse : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = (c1, swWalkOk))
    (hnxt : c1.ep c1.k < a.n) :
    sinkWalkAux ops ext gap empty policy f a =
      (swWithErr c1 swWalkInvalid swReasonTrailingData (c1.ep c1.k),
        swWalkInvalid) :=
  by apply sinkWalk_trailing <;> assumption

theorem walk_ok {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ)
    (c1 : SinkCtx σ)
    (hparse : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 = (c1, swWalkOk))
    (hnxt : ¬ c1.ep c1.k < a.n) :
    sinkWalkAux ops ext gap empty policy f a =
      (swWithErr c1 swWalkOk 0 0, swWalkOk) :=
  by apply sinkWalk_ok <;> assumption

/-! ## Frame preservation and cursor monotonicity -/

private theorem le_rfl {n : Nat} : n ≤ n := Nat.le_refl n

private theorem SinkFrame.trans {σ : Type} {a b c : SinkCtx σ}
    (h1 : SinkFrame a b) (h2 : SinkFrame b c) : SinkFrame a c := by
  rcases h1 with ⟨h1w, h1n, h1b, h1e, h1x, h1nx, h1d, h1a⟩
  rcases h2 with ⟨h2w, h2n, h2b, h2e, h2x, h2nx, h2d, h2a⟩
  exact ⟨h2w.trans h1w, h2n.trans h1n, h2b.trans h1b, h2e.trans h1e,
    h2x.trans h1x, h2nx.trans h1nx, h2d.trans h1d, h2a.trans h1a⟩

private theorem sinkWalkInvalidModel_frame {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    SinkFrame c (sinkWalkInvalidModel c reason offset).1 := by
  simp [SinkFrame, sinkWalkInvalidModel]

private theorem sinkWalkLimitModel_frame {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    SinkFrame c (sinkWalkLimitModel c reason offset).1 := by
  simp [SinkFrame, sinkWalkLimitModel]

private theorem sinkFailModel_frame {σ : Type} (c : SinkCtx σ) (e : SinkFail) :
    SinkFrame c (sinkFailModel c e).1 := by
  simp [SinkFrame, sinkFailModel]

private theorem sinkWalkBodyFirst_frame {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat) :
    SinkFrame c (sinkWalkBodyFirst ext empty c quote close).1 := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simp [hempty, SinkFrame]
  · simp only [if_neg hempty]
    by_cases hcond :
        advanceXj c.xp (quote + 1) c.nxp c.xj < c.nxp ∧
          c.xp (advanceXj c.xp (quote + 1) c.nxp c.xj) <
            quote + 1 + (close - quote - 1)
    · simp only [if_pos hcond]
      cases hval : ext.validateBody c.win quote close c.xp
          (advanceXj c.xp (quote + 1) c.nxp c.xj) c.nxp with
      | mk xj' rest =>
        rcases rest with ⟨reason, off, ret⟩
        by_cases hret : ret = 0
        · simp [hval, hret, sinkWalkInvalidModel, SinkFrame]
        · simp [hval, hret, SinkFrame]
    · simp [hcond, SinkFrame]

private theorem sinkWalkBodyPolicy_frame {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat) :
    SinkFrame c (sinkWalkBodyPolicy ext policy c quote close).1 := by
  unfold sinkWalkBodyPolicy
  dsimp only
  by_cases hpol : policy = true
  · simp only [if_pos hpol]
    by_cases hhi : c.any_hi = true
    · simp only [if_pos hhi]
      cases hscan : ext.bodyScan (fun i => c.win (quote + 1 + i))
          (close - quote - 1) with
      | mk atVal rest =>
        rcases rest with ⟨sur, pol⟩
        simp only [hscan]
        split <;> simp [SinkFrame]
    · simp [hhi, SinkFrame]
  · simp [hpol, SinkFrame]

private theorem sinkWalkBodySink_frame {σ : Type} (ops : SinkOps σ)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool) :
    SinkFrame c (sinkWalkBodySink ops c quote close is_key).1 := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall :
      (if is_key = true then ops.key c.sink quote close
       else ops.string c.sink quote close) with
  | mk σ' r =>
    cases r with
    | ok u => simp [SinkFrame]
    | error e => simp [sinkFailModel, SinkFrame]

private theorem sinkWalkBodyModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) :
    SinkFrame c (sinkWalkBodyModel ops ext empty policy c quote close is_key).1 := by
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp only [if_pos h1]
    exact sinkWalkBodyFirst_frame ext empty c quote close
  · simp only [if_neg h1]
    by_cases h2 : (sinkWalkBodyPolicy ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
        swWalkAborted
    · simp only [if_pos h2]
      exact SinkFrame.trans
        (sinkWalkBodyFirst_frame ext empty c quote close)
        (sinkWalkBodyPolicy_frame ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close)
    · simp only [if_neg h2]
      exact SinkFrame.trans
        (SinkFrame.trans (sinkWalkBodyFirst_frame ext empty c quote close)
          (sinkWalkBodyPolicy_frame ext policy
            (sinkWalkBodyFirst ext empty c quote close).1 quote close))
        (sinkWalkBodySink_frame ops
          (sinkWalkBodyPolicy ext policy
            (sinkWalkBodyFirst ext empty c quote close).1 quote close).1
          quote close is_key)

private theorem sinkStringValueAtModel_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) :
    SinkFrame c (sinkStringValueAtModel ops ext empty policy c p close n).1 := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · simp only [if_pos hge]
    exact sinkWalkInvalidModel_frame c swReasonUnexpectedEnd p
  · simp only [if_neg hge]
    exact sinkWalkBodyModel_frame ops ext empty policy c p close false

private theorem sinkScalarAtModel_frame {σ : Type} (ops : SinkOps σ)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat) :
    SinkFrame c (sinkScalarAtModel ops gap c p ip k n).1 := by
  unfold sinkScalarAtModel
  dsimp only
  repeat (split <;> try simp [SinkFrame, sinkWalkInvalidModel,
    sinkFailModel])

private theorem swWithErr_frame {σ : Type} (c : SinkCtx σ)
    (code reason offset : Nat) :
    SinkFrame c (swWithErr c code reason offset) := by
  simp [SinkFrame, swWithErr]

private theorem swWithK_frame {σ : Type} (c : SinkCtx σ) (k : Nat) :
    SinkFrame c (swWithK c k) := by
  simp [SinkFrame, swWithK]

private theorem swWithSinkK_frame {σ : Type} (c : SinkCtx σ) (s : σ)
    (k : Nat) : SinkFrame c (swWithSinkK c s k) := by
  simp [SinkFrame, swWithSinkK]

private theorem swWithSinkError_frame {σ : Type} (c : SinkCtx σ) (s : σ)
    (e : SinkFail) : SinkFrame c (swWithSinkError c s e) := by
  simp [SinkFrame, swWithSinkError]

private theorem sinkAux_frame_mono {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    ∀ f : Nat,
      (∀ (c : SinkCtx σ) (p depth k : Nat),
        SinkFrame c (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).1 ∧
          k ≤ (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).2.1) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkObjectLoopAux ops ext gap empty policy f c
            depth).1 ∧
          ((sinkObjectLoopAux ops ext gap empty policy f c depth).2 =
              swWalkOk →
            c.k ≤ (sinkObjectLoopAux ops ext gap empty policy f c
              depth).1.k)) ∧
      (∀ (c : SinkCtx σ) (depth k quote : Nat),
        SinkFrame c (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1 ∧
          ((sinkObjectMemberAux ops ext gap empty policy f c depth k
                quote).2 = swWalkOk →
            k ≤ (sinkObjectMemberAux ops ext gap empty policy f c
              depth k quote).1.k)) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkArrayLoopAux ops ext gap empty policy f c
            depth).1 ∧
          ((sinkArrayLoopAux ops ext gap empty policy f c depth).2 =
              swWalkOk →
            c.k ≤ (sinkArrayLoopAux ops ext gap empty policy f c
              depth).1.k)) ∧
      (∀ (c : SinkCtx σ) (depth k : Nat),
        SinkFrame c (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1 ∧
          ((sinkArrayStepAux ops ext gap empty policy f c depth k).2 =
              swWalkOk →
            k ≤ (sinkArrayStepAux ops ext gap empty policy f c
              depth k).1.k)) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k
      constructor
      · simp [sinkValueAtTokenAux, SinkFrame]
      · simp [sinkValueAtTokenAux]
    · intro c depth
      constructor
      · simp [sinkObjectLoopAux, SinkFrame]
      · intro h
        simp [sinkObjectLoopAux, swWalkOutOfFuel, swWalkOk] at h
    · intro c depth k quote
      constructor
      · simp [sinkObjectMemberAux, SinkFrame]
      · intro h
        simp [sinkObjectMemberAux, swWalkOutOfFuel, swWalkOk] at h
    · intro c depth
      constructor
      · simp [sinkArrayLoopAux, SinkFrame]
      · intro h
        simp [sinkArrayLoopAux, swWalkOutOfFuel, swWalkOk] at h
    · intro c depth k
      constructor
      · simp [sinkArrayStepAux, SinkFrame]
      · intro h
        simp [sinkArrayStepAux, swWalkOutOfFuel, swWalkOk] at h
  | succ f ih =>
    have ihVframe : ∀ (c : SinkCtx σ) (p depth k : Nat),
        SinkFrame c (sinkValueAtTokenAux ops ext gap empty policy f
          c p depth k).1 := fun c p d k => (ih.1 c p d k).1
    have ihVk : ∀ (c : SinkCtx σ) (p depth k : Nat),
        k ≤ (sinkValueAtTokenAux ops ext gap empty policy f c p depth k).2.1 :=
      fun c p d k => (ih.1 c p d k).2
    have ihObj : ∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkObjectLoopAux ops ext gap empty policy f c depth).1 ∧
          ((sinkObjectLoopAux ops ext gap empty policy f c depth).2 = swWalkOk →
            c.k ≤ (sinkObjectLoopAux ops ext gap empty policy f c depth).1.k) :=
      fun c d => ih.2.1 c d
    have ihMem : ∀ (c : SinkCtx σ) (depth k quote : Nat),
        SinkFrame c (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1 ∧
          ((sinkObjectMemberAux ops ext gap empty policy f c depth k quote).2 =
              swWalkOk →
            k ≤ (sinkObjectMemberAux ops ext gap empty policy f c
              depth k quote).1.k) :=
      fun c d k q => ih.2.2.1 c d k q
    have ihArr : ∀ (c : SinkCtx σ) (depth : Nat),
        SinkFrame c (sinkArrayLoopAux ops ext gap empty policy f c depth).1 ∧
          ((sinkArrayLoopAux ops ext gap empty policy f c depth).2 = swWalkOk →
            c.k ≤ (sinkArrayLoopAux ops ext gap empty policy f c depth).1.k) :=
      fun c d => ih.2.2.2.1 c d
    have ihStep : ∀ (c : SinkCtx σ) (depth k : Nat),
        SinkFrame c (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1 ∧
          ((sinkArrayStepAux ops ext gap empty policy f c depth k).2 =
              swWalkOk →
            k ≤ (sinkArrayStepAux ops ext gap empty policy f c
              depth k).1.k) :=
      fun c d k => ih.2.2.2.2 c d k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- valueAtToken
      intro c p depth k
      by_cases hp : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]
        exact ⟨by simp [SinkFrame], le_rfl⟩
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hp hb7b hd]
            exact ⟨by simp [SinkFrame], le_rfl⟩
          · cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hd hcall]
                exact ⟨by simp [SinkFrame], le_rfl⟩
              | ok u =>
                have hOL := ihObj { c with sink := σ', k := k } (depth + 1)
                cases hres : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hFr : SinkFrame { c with sink := σ', k := k } c3 := by
                    have := hOL.1; simpa [hres] using this
                  have hStepFr : SinkFrame c { c with sink := σ', k := k } := by
                    simp [SinkFrame]
                  have hFrC : SinkFrame c c3 := SinkFrame.trans hStepFr hFr
                  have hMono : r = swWalkOk → k ≤ c3.k := by
                    intro hr
                    have hcond : (sinkObjectLoopAux ops ext gap empty policy f
                        { c with sink := σ', k := k } (depth + 1)).2 =
                        swWalkOk := by
                      rw [hres]; exact hr
                    have := hOL.2 hcond
                    simpa [hres] using this
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    exact ⟨hFrC, hMono hr⟩
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    exact ⟨hFrC, le_rfl⟩
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hp hb7b hb5b hd]
              exact ⟨by simp [SinkFrame], le_rfl⟩
            · cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hb5b hd hcall]
                  exact ⟨by simp [SinkFrame], le_rfl⟩
                | ok u =>
                  have hAL := ihArr { c with sink := σ', k := k } (depth + 1)
                  cases hres : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hFr : SinkFrame { c with sink := σ', k := k } c3 := by
                      have := hAL.1; simpa [hres] using this
                    have hStepFr : SinkFrame c { c with sink := σ', k := k } := by
                      simp [SinkFrame]
                    have hFrC : SinkFrame c c3 := SinkFrame.trans hStepFr hFr
                    have hMono : r = swWalkOk → k ≤ c3.k := by
                      intro hr
                      have hcond : (sinkArrayLoopAux ops ext gap empty policy f
                          { c with sink := σ', k := k } (depth + 1)).2 =
                          swWalkOk := by
                        rw [hres]; exact hr
                      have := hAL.2 hcond
                      simpa [hres] using this
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      exact ⟨hFrC, hMono hr⟩
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      exact ⟨hFrC, le_rfl⟩
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              refine ⟨?_, by omega⟩
              exact sinkStringValueAtModel_frame ops ext empty policy c p (c.ep k) c.n
            · have hb22' : c.b p ≠ 0x22 := hb22
              rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hp hb7b hb5b hb22']
              dsimp only
              exact ⟨sinkScalarAtModel_frame ops gap c p (c.ep k) k c.n, le_rfl⟩
    · -- objectLoop
      intro c depth
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        exact ⟨by simp [SinkFrame], fun h => by
          simp [swWalkInvalid, swWalkOk] at h⟩
      · by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkK], fun _ => by
                simp [swWithSinkK]; try omega⟩
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkError], fun h => by
                simp [swWalkFailed, swWalkOk] at h⟩
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            have hM := ihMem c depth (c.k + 1) (c.ep c.k)
            exact ⟨hM.1, fun hok => by
              have := hM.2 hok
              omega⟩
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            exact ⟨by simp [SinkFrame], fun h => by
              simp [swWalkInvalid, swWalkOk] at h⟩
    · -- objectMember
      intro c depth k quote
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        exact ⟨by simp [SinkFrame], fun h => by
          simp [swWalkInvalid, swWalkOk] at h⟩
      · generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbFr : SinkFrame c wb.1 := by
          have := sinkWalkBodyModel_frame ops ext empty policy c quote (c.ep k) true
          simpa [hwb] using this
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            exact ⟨SinkFrame.trans hwbFr (swWithErr_frame wb.1 _ _ _),
              fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              exact ⟨SinkFrame.trans hwbFr (swWithErr_frame wb.1 _ _ _),
                fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hVF : SinkFrame wb.1 outV.1 := by
                have := ihVframe wb.1 (wb.1.ep (k + 2)) depth (k + 3)
                simpa [houtV] using this
              have hVk : k + 3 ≤ outV.2.1 := by
                have := ihVk wb.1 (wb.1.ep (k + 2)) depth (k + 3)
                simpa [houtV] using this
              have hCFr : SinkFrame c outV.1 := SinkFrame.trans hwbFr hVF
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  exact ⟨SinkFrame.trans hCFr (swWithErr_frame outV.1 _ _ _),
                    fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact ⟨SinkFrame.trans hCFr (swWithSinkK_frame outV.1 _ _),
                          fun _ => by simp [swWithSinkK]; omega⟩
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        exact ⟨SinkFrame.trans hCFr (swWithSinkError_frame outV.1 _ _),
                          fun h => by simp [swWalkFailed, swWalkOk] at h⟩
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        exact ⟨SinkFrame.trans hCFr (swWithErr_frame outV.1 _ _ _),
                          fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge; exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        have hM := ihMem outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1))
                        refine ⟨SinkFrame.trans hCFr hM.1, fun hok => ?_⟩
                        have hm := hM.2 hok
                        omega
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      exact ⟨SinkFrame.trans hCFr (swWithErr_frame outV.1 _ _ _),
                        fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                exact ⟨hCFr, fun h => absurd h hvalok⟩
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          exact ⟨hwbFr, fun h => absurd h hwbok⟩
    · -- arrayLoop
      intro c depth
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        exact ⟨swWithErr_frame c _ _ _, fun h => by
          simp [swWalkInvalid, swWalkOk] at h⟩
      · by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkK], fun _ => by
                simp [swWithSinkK]; try omega⟩
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              exact ⟨by simp [SinkFrame, swWithSinkError], fun h => by
                simp [swWalkFailed, swWalkOk] at h⟩
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          exact ihStep c depth c.k
    · -- arrayStep
      intro c depth k
      generalize houtV :
          sinkValueAtTokenAux ops ext gap empty policy f c
            (c.ep k) depth (k + 1) = outV
      have hVF : SinkFrame c outV.1 := by
        have := ihVframe c (c.ep k) depth (k + 1)
        simpa [houtV] using this
      have hVk : k + 1 ≤ outV.2.1 := by
        have := ihVk c (c.ep k) depth (k + 1)
        simpa [houtV] using this
      by_cases hvalok : outV.2.2 = swWalkOk
      · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
        · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
          exact ⟨SinkFrame.trans hVF (swWithErr_frame outV.1 _ _ _),
            fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
        · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
          · cases hcall : ops.endArray outV.1.sink with
            | mk σ' br =>
              cases br with
              | ok u =>
                rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                exact ⟨SinkFrame.trans hVF (swWithSinkK_frame outV.1 _ _),
                  fun _ => by simp [swWithSinkK]; omega⟩
              | error e =>
                rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                exact ⟨SinkFrame.trans hVF (swWithSinkError_frame outV.1 _ _),
                  fun h => by simp [swWalkFailed, swWalkOk] at h⟩
          · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
            · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              have hS := ihStep outV.1 depth (outV.2.1 + 1)
              refine ⟨SinkFrame.trans hVF hS.1, fun hok => ?_⟩
              have hm := hS.2 hok
              omega
            · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact ⟨SinkFrame.trans hVF (swWithErr_frame outV.1 _ _ _),
                fun h => by simp [swWalkInvalid, swWalkOk] at h⟩
      · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
        exact ⟨hVF, fun h => absurd h hvalok⟩

theorem valueAtToken_frame {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (p depth k : Nat) :
    SinkFrame c (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).1 := by
  have h := ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelV L c.depth_lim k depth)).1 c p depth k).1
  simpa [sinkValueAtTokenModel] using h

theorem valueAtToken_k_mono {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (p depth k : Nat) :
    k ≤ (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).2.1 := by
  have h := ((sinkAux_frame_mono ops ext gap empty policy
    (swFuelV L c.depth_lim k depth)).1 c p depth k).2
  simpa [sinkValueAtTokenModel] using h

/-! ## Width, sentinel, and callee adequacy -/

theorem valueAtToken_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (p depth k : Nat)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hck : CursorBound L c.k) (hk : CursorBound L k) :
    (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).2.2 ≠
      swWalkOutOfFuel :=
  sinkValueAtTokenModel_no_exhaust ops ext gap empty policy L c p depth k
    hsent hL hck hk

theorem valueAtToken_width {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (p depth k : Nat)
    (hw : SinkCtxWidth c L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hck : CursorBound L c.k) (hk : CursorBound L k) :
    SinkCtxWidth
      (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).1 L :=
  sinkValueAtTokenModel_width ops ext gap empty policy L c p depth k
    hw hext hsent hL hck hk

theorem objectLoop_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hck : CursorBound L c.k) :
    (sinkObjectLoopModel ops ext gap empty policy L c depth).2 ≠
      swWalkOutOfFuel :=
  sinkObjectLoopModel_no_exhaust ops ext gap empty policy L c depth
    hsent hL hck

theorem arrayLoop_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hck : CursorBound L c.k) :
    (sinkArrayLoopModel ops ext gap empty policy L c depth).2 ≠
      swWalkOutOfFuel :=
  sinkArrayLoopModel_no_exhaust ops ext gap empty policy L c depth
    hsent hL hck

theorem parseValueAt_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (c : SinkCtx σ) (depth : Nat)
    (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
    (hk1 : CursorBound L (c.k + 1)) :
    (sinkParseValueAtModel ops ext gap empty policy L c depth).2 ≠
      swWalkOutOfFuel :=
  sinkParseValueAtModel_no_exhaust ops ext gap empty policy L c depth
    hsent hL hk1

theorem walk_no_exhaust {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ)
    (hsent : SinkSentinel a.ep a.n L) (hL : L + 20 < 2 ^ 64) :
    (sinkWalkModel ops ext gap empty policy L a).2 ≠ swWalkOutOfFuel :=
  sinkWalkModel_no_exhaust ops ext gap empty policy L a hsent hL

theorem walk_source_wellFormed {σ : Type} (ops : SinkOps σ)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (L : Nat) (a : SinkWalkArgs σ)
    (hw : SinkWalkWidth a L) (hext : SinkWalkExternsWidth ext)
    (hsent : SinkSentinel a.ep a.n L) (hL : L + 20 < 2 ^ 64) :
    (sinkWalkModel ops ext gap empty policy L a).2 ≠ swWalkOutOfFuel ∧
      SinkCtxWidth (sinkWalkModel ops ext gap empty policy L a).1 L :=
  sinkWalkModel_source_wellFormed ops ext gap empty policy L a hw hext
    hsent hL

/-! ## Non-vacuity witnesses -/

theorem valueAtToken_witness_ge_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      true false 0 c 0 0 0).2.2 = swWalkInvalid := by
  have h := valueAtToken_ge_refuse witnessOkOps witnessPassExterns witnessNoGap
    true false 0 (wbCtx (wbBytes []) (wbEp []) 0 0 10) 0 0 0
    (by simp [wbCtx, witnessCtx])
  simpa [wbCtx] using congrArg (fun q : SinkCtx Nat × Nat × Nat => q.2.2) h

theorem valueAtToken_witness_object_limit :
    let c := wbCtx (wbBytes [0x7B]) (wbEp []) 10 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      true false 0 c 0 10 0).2.2 = swWalkLimit := by
  have h := valueAtToken_object_limit witnessOkOps witnessPassExterns witnessNoGap
    true false 0 (wbCtx (wbBytes [0x7B]) (wbEp []) 10 0 10) 0 10 0
    (by simp [wbCtx, witnessCtx]) (by simp [wbCtx, witnessCtx, wbBytes, wbEp])
    (by simp [wbCtx, witnessCtx])
  simpa [wbCtx] using congrArg (fun q : SinkCtx Nat × Nat × Nat => q.2.2) h

theorem valueAtToken_witness_object_begin_fail :
    let c := wbCtx (wbBytes [0x7B]) (wbEp []) 10 0 10
    (sinkValueAtTokenModel wbObjFailOps witnessPassExterns witnessNoGap
      true false 0 c 0 0 0).2.2 = swWalkFailed := by
  have h := valueAtToken_object_begin_fail wbObjFailOps witnessPassExterns
    witnessNoGap true false 0 (wbCtx (wbBytes [0x7B]) (wbEp []) 10 0 10)
    0 0 0 0 .noMemory
    (by simp [wbCtx, witnessCtx]) (by simp [wbCtx, witnessCtx, wbBytes, wbEp])
    (by simp [wbCtx, witnessCtx]) (by rfl)
  simpa [wbCtx] using congrArg (fun q : SinkCtx Nat × Nat × Nat => q.2.2) h

theorem valueAtToken_witness_object_loop_ok :
    let c := wbCtx (wbBytes [0x7B, 0x7D]) (wbEp [0, 1]) 10 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      false false 0 c 0 0 1).2.2 = swWalkOk := by
  simpa [sinkValueAtTokenModel, swFuelV] using witness_valueAtToken_object_loop_ok

theorem valueAtToken_witness_object_loop_fail :
    let c := wbCtx (wbBytes [0x7B]) (wbEp [0, 10]) 10 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      true false 0 c 0 0 1).2.2 = swWalkInvalid := by
  simpa [sinkValueAtTokenModel, swFuelV] using witness_valueAtToken_object_loop_fail

theorem valueAtToken_witness_array_loop_ok :
    let c := wbCtx (wbBytes [0x5B, 0x5D]) (wbEp [0, 1]) 10 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      false false 0 c 0 0 1).2.2 = swWalkOk := by
  simpa [sinkValueAtTokenModel, swFuelV] using witness_valueAtToken_array_loop_ok

theorem valueAtToken_witness_array_loop_fail :
    let c := wbCtx (wbBytes [0x5B]) (wbEp [0, 10]) 10 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      true false 0 c 0 0 1).2.2 = swWalkInvalid := by
  simpa [sinkValueAtTokenModel, swFuelV] using witness_valueAtToken_array_loop_fail

theorem valueAtToken_witness_array_limit :
    let c := wbCtx (wbBytes [0x5B]) (wbEp []) 10 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      true false 0 c 0 10 0).2.2 = swWalkLimit := by
  have h := valueAtToken_array_limit witnessOkOps witnessPassExterns witnessNoGap
    true false 0 (wbCtx (wbBytes [0x5B]) (wbEp []) 10 0 10) 0 10 0
    (by simp [wbCtx, witnessCtx]) (by simp [wbCtx, witnessCtx, wbBytes, wbEp])
    (by simp [wbCtx, witnessCtx, wbBytes, wbEp])
    (by simp [wbCtx, witnessCtx])
  simpa [wbCtx] using congrArg (fun q : SinkCtx Nat × Nat × Nat => q.2.2) h

theorem valueAtToken_witness_array_begin_fail :
    let c := wbCtx (wbBytes [0x5B]) (wbEp []) 10 0 10
    (sinkValueAtTokenModel wbArrFailOps witnessPassExterns witnessNoGap
      true false 0 c 0 0 0).2.2 = swWalkFailed := by
  have h := valueAtToken_array_begin_fail wbArrFailOps witnessPassExterns
    witnessNoGap true false 0 (wbCtx (wbBytes [0x5B]) (wbEp []) 10 0 10)
    0 0 0 0 .noMemory
    (by simp [wbCtx, witnessCtx]) (by simp [wbCtx, witnessCtx, wbBytes, wbEp])
    (by simp [wbCtx, witnessCtx, wbBytes, wbEp])
    (by simp [wbCtx, witnessCtx]) (by rfl)
  simpa [wbCtx] using congrArg (fun q : SinkCtx Nat × Nat × Nat => q.2.2) h

theorem valueAtToken_witness_string_ok :
    let c := wbCtx (wbBytes [0x22]) (wbEp [0, 2]) 10 0 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      true false 0 c 0 0 1).2.2 = swWalkOk := by
  simp [sinkValueAtTokenModel, swFuelV, sinkValueAtTokenAux,
    sinkStringValueAtModel, sinkWalkBodyModel, sinkWalkBodyFirst,
    sinkWalkBodyPolicy, sinkWalkBodySink, wbCtx, witnessCtx, wbBytes, wbEp,
    witnessOkOps, witnessPassExterns, witnessNoGap, swWalkOk, swWalkInvalid,
    swReasonUnexpectedEnd, sinkWalkInvalidModel, swWithErr, swWithSinkK]

theorem valueAtToken_witness_scalar :
    let c := wbCtx (wbBytes [0x78]) (wbEp [0, 1]) 10 1 10
    (sinkValueAtTokenModel witnessOkOps witnessPassExterns witnessNoGap
      true false 0 c 0 0 1).2.2 = swWalkInvalid := by
  simp [sinkValueAtTokenModel, swFuelV, sinkValueAtTokenAux,
    sinkScalarAtModel, sinkScalarEe, sinkScanAux, wbCtx, witnessCtx,
    wbBytes, wbEp, witnessOkOps, witnessPassExterns, witnessNoGap,
    sinkNumberLead, sinkLiteralSelect, sinkIsWs, sinkWalkInvalidModel,
    swWalkInvalid, swReasonUnexpectedByte]

theorem objectLoop_witness_first_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid :=
  witness_objectLoop_first_refuse

theorem objectLoop_witness_first_close_ok :
    let c := wbCtx (wbBytes [0x7D]) (wbEp [0]) 10 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkOk :=
  witness_objectLoop_first_close_ok

theorem objectLoop_witness_first_close_fail :
    let c := wbCtx (wbBytes [0x7D]) (wbEp [0]) 10 0 10
    (sinkObjectLoopAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkFailed :=
  witness_objectLoop_first_close_fail

theorem objectLoop_witness_first_bad_quote :
    let c := wbCtx (wbBytes [0x78]) (wbEp [0]) 10 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid :=
  witness_objectLoop_first_bad_quote

theorem objectLoop_witness_first_key :
    let c := wbCtx (wbBytes [0x22]) (wbEp [0, 10]) 10 0 10
    (sinkObjectLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0).2 = swWalkInvalid :=
  witness_objectLoop_first_key

theorem objectMember_witness_close_ge :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_close_ge

theorem objectMember_witness_walkBody_fail :
    let c := wbCtx (wbBytes []) (wbEp [3]) 10 0 10
    (sinkObjectMemberAux witnessKeyFailOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkFailed :=
  witness_objectMember_walkBody_fail

theorem objectMember_witness_colon_ge :
    let c := wbCtx (wbBytes []) (wbEp [3, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_colon_ge

theorem objectMember_witness_colon_byte :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0x78]) (wbEp [3, 4]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_colon_byte

theorem objectMember_witness_value_fail :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0x3A]) (wbEp [3, 4, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_value_fail

theorem objectMember_witness_after_ge :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22]) (wbEp [3, 4, 5, 7, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_after_ge

theorem objectMember_witness_after_close_ok :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x7D])
      (wbEp [3, 4, 5, 7, 6]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkOk :=
  witness_objectMember_after_close_ok

theorem objectMember_witness_after_close_fail :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x7D])
      (wbEp [3, 4, 5, 7, 6]) 10 0 10
    (sinkObjectMemberAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkFailed :=
  witness_objectMember_after_close_fail

theorem objectMember_witness_after_bad_comma :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x78])
      (wbEp [3, 4, 5, 7, 6]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_after_bad_comma

theorem objectMember_witness_next_key_refuse :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x2C])
      (wbEp [3, 4, 5, 7, 6, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_next_key_refuse

theorem objectMember_witness_next_key :
    let c := wbCtx
      (wbBytes [0, 0, 0, 0, 0x3A, 0x22, 0x2C, 0x22])
      (wbEp [3, 4, 5, 7, 6, 7, 10]) 10 0 10
    (sinkObjectMemberAux witnessOkOps witnessPassExterns witnessNoGap
      true false 3 c 0 0 0).2 = swWalkInvalid :=
  witness_objectMember_next_key

theorem arrayStep_witness_value_fail :
    let c := wbCtx (wbBytes []) (wbEp [10]) 10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkInvalid :=
  witness_arrayStep_value_fail

theorem arrayStep_witness_after_ge :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22]) (wbEp [5, 7, 10])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkInvalid :=
  witness_arrayStep_after_ge

theorem arrayStep_witness_after_close_ok :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x5D]) (wbEp [5, 7, 6])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkOk :=
  witness_arrayStep_after_close_ok

theorem arrayStep_witness_after_close_fail :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x5D]) (wbEp [5, 7, 6])
      10 0 10
    (sinkArrayStepAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkFailed :=
  witness_arrayStep_after_close_fail

theorem arrayStep_witness_after_bad_comma :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x78]) (wbEp [5, 7, 6])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 2 c 0 0).2 = swWalkInvalid :=
  witness_arrayStep_after_bad_comma

theorem arrayStep_witness_next :
    let c := wbCtx (wbBytes [0, 0, 0, 0, 0, 0x22, 0x2C]) (wbEp [5, 7, 6, 10])
      10 0 10
    (sinkArrayStepAux witnessOkOps witnessPassExterns witnessNoGap
      true false 3 c 0 0).2 = swWalkInvalid :=
  witness_arrayStep_next

theorem arrayLoop_witness_first_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkArrayLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid :=
  witness_arrayLoop_first_refuse

theorem arrayLoop_witness_first_close_ok :
    let c := wbCtx (wbBytes [0x5D]) (wbEp [0]) 10 0 10
    (sinkArrayLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkOk :=
  witness_arrayLoop_first_close_ok

theorem arrayLoop_witness_first_close_fail :
    let c := wbCtx (wbBytes [0x5D]) (wbEp [0]) 10 0 10
    (sinkArrayLoopAux wbEndFailOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkFailed :=
  witness_arrayLoop_first_close_fail

theorem arrayLoop_witness_value :
    let c := wbCtx (wbBytes [0x78]) (wbEp [0, 1]) 10 0 10
    (sinkArrayLoopAux witnessOkOps witnessPassExterns witnessNoGap
      true false 3 c 0).2 = swWalkInvalid :=
  witness_arrayLoop_value

theorem parseValueAt_witness_ge_refuse :
    let c := wbCtx (wbBytes []) (wbEp []) 0 0 10
    (sinkParseValueAtAux witnessOkOps witnessPassExterns witnessNoGap
      true false 1 c 0).2 = swWalkInvalid :=
  witness_parseValueAt_ge_refuse

theorem parseValueAt_witness_string_ok :
    let c := wbCtx (wbBytes [0x22]) (wbEp [0, 2]) 5 0 10
    (sinkParseValueAtAux witnessOkOps witnessPassExterns witnessNoGap
      true true 1 c 0).2 = swWalkOk :=
  witness_parseValueAt_string_ok

theorem walk_witness_parse_fail :
    let a := wbArgs (wbBytes []) 0 (wbEp [])
    (sinkWalkModel witnessOkOps witnessPassExterns witnessNoGap
      true false 3 a).2 = swWalkInvalid :=
  witness_walk_parse_fail

theorem walk_witness_trailing :
    let a := wbArgs (wbBytes [0x22]) 2 (wbEp [0, 1, 0])
    (sinkWalkModel witnessOkOps witnessPassExterns witnessNoGap
      true false 3 a).2 = swWalkInvalid :=
  witness_walk_trailing

theorem walk_witness_ok :
    let a := wbArgs (wbBytes [0x22]) 2 (wbEp [0, 1, 2])
    (sinkWalkModel witnessOkOps witnessPassExterns witnessNoGap
      true false 3 a).2 = swWalkOk :=
  witness_walk_ok

/-! ## Packaged closure -/

theorem valueAtToken_source_closure :
    (sinkValueAtTokenSha256 =
        "7fa987c629d282b39815e0498987cc035f81f90a5989ac2c5401ea0e1c66ff55" ∧
      (⟨"sink.valueAtToken", "python/src/zigolean_sink.zig", 458, 493,
          sinkValueAtTokenSha256⟩ : SinkWalkSourcePin) ∈
        sinkRecursiveClosureSourcePins) ∧
      valueAtTokenSinkSourceText.length > 0 ∧
      (sinkValueAtTokenSha256.length = 64 ∧
        sinkValueAtTokenSha256.toList.all (fun c =>
          decide ((0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) ∨
            (0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66))) = true) ∧
      (∀ {σ : Type} (ops : SinkOps σ) (ext : SinkWalkExterns)
          (gap : SinkGapRecoverOp) (empty policy : Bool) (L : Nat)
          (c : SinkCtx σ) (p depth k : Nat),
        SinkFrame c (sinkValueAtTokenModel ops ext gap empty policy L
          c p depth k).1 ∧
          k ≤ (sinkValueAtTokenModel ops ext gap empty policy L
            c p depth k).2.1 ∧
          (∀ (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
            (hck : CursorBound L c.k) (hk : CursorBound L k),
            (sinkValueAtTokenModel ops ext gap empty policy L c p depth k).2.2 ≠
              swWalkOutOfFuel) ∧
          (∀ (hw : SinkCtxWidth c L) (hext : SinkWalkExternsWidth ext)
            (hsent : SinkSentinel c.ep c.n L) (hL : L + 20 < 2 ^ 64)
            (hck : CursorBound L c.k) (hk : CursorBound L k),
            SinkCtxWidth (sinkValueAtTokenModel ops ext gap empty policy L
              c p depth k).1 L)) := by
  refine ⟨valueAtToken_source_pin, valueAtToken_source_text_nonempty,
    valueAtToken_source_digest_shape, ?_⟩
  intro σ ops ext gap empty policy L c p depth k
  refine ⟨valueAtToken_frame ops ext gap empty policy L c p depth k,
    valueAtToken_k_mono ops ext gap empty policy L c p depth k, ?_, ?_⟩
  · intro hsent hL hck hk
    exact valueAtToken_no_exhaust ops ext gap empty policy L c p depth k
      hsent hL hck hk
  · intro hw hext hsent hL hck hk
    exact valueAtToken_width ops ext gap empty policy L c p depth k hw hext
      hsent hL hck hk

/-! ## Axiom census -/

#print axioms valueAtToken_source_pin
#print axioms valueAtToken_source_text_nonempty
#print axioms valueAtToken_source_digest_shape
#print axioms valueAtToken_ge_refuse
#print axioms valueAtToken_object_limit
#print axioms valueAtToken_object_begin_fail
#print axioms valueAtToken_object_loop_fail
#print axioms valueAtToken_object_loop_ok
#print axioms valueAtToken_array_limit
#print axioms valueAtToken_array_begin_fail
#print axioms valueAtToken_array_loop_fail
#print axioms valueAtToken_array_loop_ok
#print axioms valueAtToken_string
#print axioms valueAtToken_scalar
#print axioms parseValueAt_eq
#print axioms objectLoop_first_refuse
#print axioms objectLoop_first_close_ok
#print axioms objectLoop_first_close_fail
#print axioms objectLoop_first_bad_quote
#print axioms objectLoop_first_key
#print axioms objectMember_close_ge
#print axioms objectMember_walkBody_fail
#print axioms objectMember_colon_ge
#print axioms objectMember_colon_byte
#print axioms objectMember_value_fail
#print axioms objectMember_after_ge
#print axioms objectMember_after_close_ok
#print axioms objectMember_after_close_fail
#print axioms objectMember_after_bad_comma
#print axioms objectMember_next_key_refuse
#print axioms objectMember_next_key
#print axioms arrayLoop_first_refuse
#print axioms arrayLoop_first_close_ok
#print axioms arrayLoop_first_close_fail
#print axioms arrayLoop_value
#print axioms arrayStep_value_fail
#print axioms arrayStep_after_ge
#print axioms arrayStep_after_close_ok
#print axioms arrayStep_after_close_fail
#print axioms arrayStep_after_bad_comma
#print axioms arrayStep_next
#print axioms walk_parse_fail
#print axioms walk_trailing
#print axioms walk_ok
#print axioms valueAtToken_frame
#print axioms valueAtToken_k_mono
#print axioms valueAtToken_no_exhaust
#print axioms valueAtToken_width
#print axioms objectLoop_no_exhaust
#print axioms arrayLoop_no_exhaust
#print axioms parseValueAt_no_exhaust
#print axioms walk_no_exhaust
#print axioms walk_source_wellFormed
#print axioms valueAtToken_witness_ge_refuse
#print axioms valueAtToken_witness_object_limit
#print axioms valueAtToken_witness_object_begin_fail
#print axioms valueAtToken_witness_object_loop_ok
#print axioms valueAtToken_witness_object_loop_fail
#print axioms valueAtToken_witness_array_loop_ok
#print axioms valueAtToken_witness_array_loop_fail
#print axioms valueAtToken_witness_array_limit
#print axioms valueAtToken_witness_array_begin_fail
#print axioms valueAtToken_witness_string_ok
#print axioms valueAtToken_witness_scalar
#print axioms objectLoop_witness_first_refuse
#print axioms objectLoop_witness_first_close_ok
#print axioms objectLoop_witness_first_close_fail
#print axioms objectLoop_witness_first_bad_quote
#print axioms objectLoop_witness_first_key
#print axioms objectMember_witness_close_ge
#print axioms objectMember_witness_walkBody_fail
#print axioms objectMember_witness_colon_ge
#print axioms objectMember_witness_colon_byte
#print axioms objectMember_witness_value_fail
#print axioms objectMember_witness_after_ge
#print axioms objectMember_witness_after_close_ok
#print axioms objectMember_witness_after_close_fail
#print axioms objectMember_witness_after_bad_comma
#print axioms objectMember_witness_next_key_refuse
#print axioms objectMember_witness_next_key
#print axioms arrayLoop_witness_first_refuse
#print axioms arrayLoop_witness_first_close_ok
#print axioms arrayLoop_witness_first_close_fail
#print axioms arrayLoop_witness_value
#print axioms arrayStep_witness_value_fail
#print axioms arrayStep_witness_after_ge
#print axioms arrayStep_witness_after_close_ok
#print axioms arrayStep_witness_after_close_fail
#print axioms arrayStep_witness_after_bad_comma
#print axioms arrayStep_witness_next
#print axioms parseValueAt_witness_ge_refuse
#print axioms parseValueAt_witness_string_ok
#print axioms walk_witness_parse_fail
#print axioms walk_witness_trailing
#print axioms walk_witness_ok
#print axioms valueAtToken_source_closure

end Zjson.ParserProof.FusedRefinement
