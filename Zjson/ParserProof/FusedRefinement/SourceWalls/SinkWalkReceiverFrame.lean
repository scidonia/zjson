/-
Generic receiver-state preservation for the serializing sink walk model
(`SinkWalkRecursiveClosure`).

The walk only changes the receiver through the nine `SinkOps` methods; every
context-only write (refusal records, error capture, cursor updates) leaves
`SinkCtx.sink` untouched.  The theorem `sinkWalkModel_sink_invariant` packages
that observation as a reusable source-level invariant for any receiver
predicate preserved by those nine methods, so concrete `SinkWalkOps`
implementations can derive `SinkWalkOps.Spec.walk_state_contract` receiver
properties without re-running the five-function mutual induction.
-/
import Zjson.ParserProof.FusedRefinement.SinkWalkRecursiveClosure
import Zjson.MemoryBridge.FusedDomContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Zjson.ParserProof.FusedRefinement

open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.SourceClosure

/-- A receiver predicate is preserved by all nine sink methods. -/
private structure SinkOpsPreserves {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) : Prop where
  beginObject : ∀ st, P st → ∀ out, ops.beginObject st = out → P out.1
  beginArray : ∀ st, P st → ∀ out, ops.beginArray st = out → P out.1
  endObject : ∀ st, P st → ∀ out, ops.endObject st = out → P out.1
  endArray : ∀ st, P st → ∀ out, ops.endArray st = out → P out.1
  key : ∀ st, P st → ∀ a b out, ops.key st a b = out → P out.1
  string : ∀ st, P st → ∀ a b out, ops.string st a b = out → P out.1
  number : ∀ st, P st → ∀ a b out, ops.number st a b = out → P out.1
  boolean : ∀ st, P st → ∀ b out, ops.boolean st b = out → P out.1
  nullValue : ∀ st, P st → ∀ out, ops.nullValue st = out → P out.1

/-! ## Closed helper bodies preserve the receiver state -/

private theorem sinkWalkInvalidModel_sink_eq {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    (sinkWalkInvalidModel c reason offset).1.sink = c.sink := by
  simp [sinkWalkInvalidModel]

private theorem sinkWalkLimitModel_sink_eq {σ : Type} (c : SinkCtx σ)
    (reason offset : Nat) :
    (sinkWalkLimitModel c reason offset).1.sink = c.sink := by
  simp [sinkWalkLimitModel]

private theorem sinkFailModel_sink_eq {σ : Type} (c : SinkCtx σ)
    (e : SinkFail) :
    (sinkFailModel c e).1.sink = c.sink := by
  simp [sinkFailModel]

private theorem swWithErr_sink_eq {σ : Type} (c : SinkCtx σ)
    (code reason offset : Nat) :
    (swWithErr c code reason offset).sink = c.sink := by
  simp [swWithErr]

private theorem swWithSinkK_sink_eq {σ : Type} (c : SinkCtx σ) (s : σ)
    (k : Nat) :
    (swWithSinkK c s k).sink = s := by
  simp [swWithSinkK]

private theorem swWithSinkError_sink_eq {σ : Type} (c : SinkCtx σ) (s : σ)
    (e : SinkFail) :
    (swWithSinkError c s e).sink = s := by
  simp [swWithSinkError]

private theorem sinkWalkBodyFirst_sink {σ : Type} (ext : SinkWalkExterns)
    (empty : Bool) (c : SinkCtx σ) (quote close : Nat) :
    (sinkWalkBodyFirst ext empty c quote close).1.sink = c.sink := by
  unfold sinkWalkBodyFirst
  dsimp only
  by_cases hempty : empty = true
  · simp [hempty]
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
        · simp [hval, hret, sinkWalkInvalidModel]
        · simp [hval, hret]
    · simp [hcond]

private theorem sinkWalkBodyPolicy_sink {σ : Type} (ext : SinkWalkExterns)
    (policy : Bool) (c : SinkCtx σ) (quote close : Nat) :
    (sinkWalkBodyPolicy ext policy c quote close).1.sink = c.sink := by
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
        split <;> simp
    · simp [hhi]
  · simp [hpol]

private theorem sinkWalkBodySink_sink {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) (hpres : SinkOpsPreserves ops P)
    (c : SinkCtx σ) (quote close : Nat) (is_key : Bool)
    (h : P c.sink) :
    P (sinkWalkBodySink ops c quote close is_key).1.sink := by
  unfold sinkWalkBodySink
  dsimp only
  cases hcall :
      (if is_key = true then ops.key c.sink quote close
       else ops.string c.sink quote close) with
  | mk σ' r =>
    have hσ' : P σ' := by
      by_cases hk : is_key = true
      · simp [hk] at hcall
        exact hpres.key c.sink h quote close (σ', r) hcall
      · have hkf : is_key = false := by cases is_key <;> simp_all
        simp [hkf] at hcall
        exact hpres.string c.sink h quote close (σ', r) hcall
    cases r with
    | ok u => simpa [hcall] using hσ'
    | error e => simpa [hcall, sinkFailModel] using hσ'

private theorem sinkWalkBodyModel_sink {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) (hpres : SinkOpsPreserves ops P)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (quote close : Nat) (is_key : Bool) (h : P c.sink) :
    P (sinkWalkBodyModel ops ext empty policy c quote close is_key).1.sink := by
  unfold sinkWalkBodyModel
  dsimp only
  by_cases h1 : (sinkWalkBodyFirst ext empty c quote close).2 = swWalkInvalid
  · simp only [if_pos h1]
    rw [sinkWalkBodyFirst_sink ext empty c quote close]
    exact h
  · simp only [if_neg h1]
    have hfirst : P (sinkWalkBodyFirst ext empty c quote close).1.sink := by
      rw [sinkWalkBodyFirst_sink ext empty c quote close]
      exact h
    by_cases h2 : (sinkWalkBodyPolicy ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close).2 =
        swWalkAborted
    · simp only [if_pos h2]
      rw [sinkWalkBodyPolicy_sink ext policy
        (sinkWalkBodyFirst ext empty c quote close).1 quote close]
      exact hfirst
    · simp only [if_neg h2]
      have hsecond : P (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1.sink := by
        rw [sinkWalkBodyPolicy_sink ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close]
        exact hfirst
      exact sinkWalkBodySink_sink ops P hpres
        (sinkWalkBodyPolicy ext policy
          (sinkWalkBodyFirst ext empty c quote close).1 quote close).1
        quote close is_key hsecond

private theorem sinkStringValueAtModel_sink {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) (hpres : SinkOpsPreserves ops P)
    (ext : SinkWalkExterns) (empty policy : Bool) (c : SinkCtx σ)
    (p close n : Nat) (h : P c.sink) :
    P (sinkStringValueAtModel ops ext empty policy c p close n).1.sink := by
  unfold sinkStringValueAtModel
  by_cases hge : close ≥ n
  · simp only [if_pos hge]
    rw [sinkWalkInvalidModel_sink_eq c swReasonUnexpectedEnd p]
    exact h
  · simp only [if_neg hge]
    exact sinkWalkBodyModel_sink ops P hpres ext empty policy c p close false h

private theorem sinkScalarAtModel_sink {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) (hpres : SinkOpsPreserves ops P)
    (gap : SinkGapRecoverOp) (c : SinkCtx σ) (p ip k n : Nat)
    (h : P c.sink) :
    P (sinkScalarAtModel ops gap c p ip k n).1.sink := by
  unfold sinkScalarAtModel
  dsimp only
  by_cases hlead : sinkNumberLead (c.b p) = true
  · simp only [if_pos hlead]
    cases hnum : numGrammarModel (fun j => c.b (p + j))
        (sinkScalarEe c.b p ip - p) with
    | mk okb eiOpt =>
      cases okb with
      | true =>
        cases hcall : ops.number c.sink p (sinkScalarEe c.b p ip) with
        | mk σ' r =>
          have hσ' : P σ' :=
            hpres.number c.sink h p (sinkScalarEe c.b p ip) (σ', r) hcall
          cases r with
          | ok u =>
            cases u
            by_cases h1 : sinkScalarEe c.b p ip < ip
            · by_cases h2 :
                  sinkSecondTokenQ c.b (sinkScalarEe c.b p ip) ip < ip
              · simp [hlead, hnum, hcall, h1, h2, sinkWalkInvalidModel, hσ']
              · simp [hlead, hnum, hcall, h1, h2, hσ']
            · simp [hlead, hnum, hcall, h1, hσ']
          | error e =>
            simp [hlead, hnum, hcall, sinkFailModel, hσ']
      | false =>
        simp [hlead, hnum, sinkWalkInvalidModel, h]
  · simp only [if_neg hlead]
    cases hsel : sinkLiteralSelect (c.b p) with
    | none =>
      simp [hlead, hsel, sinkWalkInvalidModel, h]
    | some x =>
      rcases x with ⟨lit, ln, isBool, val⟩
      cases hlit : neLitModel (fun j => c.b (p + j))
          (sinkScalarEe c.b p ip - p) lit ln with
      | mk okb eiOpt =>
        cases okb with
        | true =>
          cases hcall :
              (if isBool then ops.boolean c.sink val
               else ops.nullValue c.sink) with
          | mk σ' r =>
            have hσ' : P σ' := by
              by_cases hb : isBool = true
              · simp [hb] at hcall
                exact hpres.boolean c.sink h val (σ', r) hcall
              · have hbf : isBool = false := by cases isBool <;> simp_all
                simp [hbf] at hcall
                exact hpres.nullValue c.sink h (σ', r) hcall
            cases r with
            | ok u =>
              cases u
              by_cases h1 : sinkScalarEe c.b p ip < ip
              · by_cases h2 :
                    sinkSecondTokenQ c.b (sinkScalarEe c.b p ip) ip < ip
                · simp [hlead, hsel, hlit, hcall, h1, h2,
                    sinkWalkInvalidModel, hσ']
                · simp [hlead, hsel, hlit, hcall, h1, h2, hσ']
              · simp [hlead, hsel, hlit, hcall, h1, hσ']
            | error e =>
              simp [hlead, hsel, hlit, hcall, sinkFailModel, hσ']
        | false =>
          simp [hlead, hsel, hlit, sinkWalkInvalidModel, h]

/-! ## Mutual walk induction -/

private theorem sinkAux_sink_preserve {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) (hpres : SinkOpsPreserves ops P)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) :
    ∀ f : Nat,
      (∀ (c : SinkCtx σ) (p depth k : Nat),
        P c.sink → P (sinkValueAtTokenAux ops ext gap empty policy f
            c p depth k).1.sink) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        P c.sink → P (sinkObjectLoopAux ops ext gap empty policy f c
            depth).1.sink) ∧
      (∀ (c : SinkCtx σ) (depth k quote : Nat),
        P c.sink → P (sinkObjectMemberAux ops ext gap empty policy f c
            depth k quote).1.sink) ∧
      (∀ (c : SinkCtx σ) (depth : Nat),
        P c.sink → P (sinkArrayLoopAux ops ext gap empty policy f c
            depth).1.sink) ∧
      (∀ (c : SinkCtx σ) (depth k : Nat),
        P c.sink → P (sinkArrayStepAux ops ext gap empty policy f c
            depth k).1.sink) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c p depth k h
      simpa [sinkValueAtTokenAux] using h
    · intro c depth h
      simpa [sinkObjectLoopAux] using h
    · intro c depth k quote h
      simpa [sinkObjectMemberAux] using h
    · intro c depth h
      simpa [sinkArrayLoopAux] using h
    · intro c depth k h
      simpa [sinkArrayStepAux] using h
  | succ f ih =>
    have ihV : ∀ (c : SinkCtx σ) (p depth k : Nat),
        P c.sink → P (sinkValueAtTokenAux ops ext gap empty policy f
          c p depth k).1.sink := ih.1
    have ihObj : ∀ (c : SinkCtx σ) (depth : Nat),
        P c.sink → P (sinkObjectLoopAux ops ext gap empty policy f c
          depth).1.sink := ih.2.1
    have ihMem : ∀ (c : SinkCtx σ) (depth k quote : Nat),
        P c.sink → P (sinkObjectMemberAux ops ext gap empty policy f c
          depth k quote).1.sink := ih.2.2.1
    have ihArr : ∀ (c : SinkCtx σ) (depth : Nat),
        P c.sink → P (sinkArrayLoopAux ops ext gap empty policy f c
          depth).1.sink := ih.2.2.2.1
    have ihStep : ∀ (c : SinkCtx σ) (depth k : Nat),
        P c.sink → P (sinkArrayStepAux ops ext gap empty policy f c
          depth k).1.sink := ih.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- valueAtToken
      intro c p depth k h
      by_cases hp : p ≥ c.n
      · rw [sinkValueAtTokenAux_ge_refuse ops ext gap empty policy f c p depth k hp]
        simpa using h
      · by_cases hb7b : c.b p = 0x7B
        · by_cases hd : depth ≥ c.depth_lim
          · rw [sinkValueAtTokenAux_object_limit ops ext gap empty policy f c p depth k hp hb7b hd]
            simpa using h
          · cases hcall : ops.beginObject c.sink with
            | mk σ' br =>
              cases br with
              | error e =>
                rw [sinkValueAtTokenAux_object_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hd hcall]
                have hσ' := hpres.beginObject c.sink h (σ', .error e) hcall
                simpa using hσ'
              | ok u =>
                have hσ' := hpres.beginObject c.sink h (σ', .ok u) hcall
                have hOL : P (sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1)).1.sink :=
                  ihObj { c with sink := σ', k := k } (depth + 1) (by simpa using hσ')
                cases hres : sinkObjectLoopAux ops ext gap empty policy f
                    { c with sink := σ', k := k } (depth + 1) with
                | mk c3 r =>
                  have hc3 : P c3.sink := by simpa [hres] using hOL
                  by_cases hr : r = swWalkOk
                  · rw [sinkValueAtTokenAux_object_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    simpa using hc3
                  · rw [sinkValueAtTokenAux_object_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hd hcall hres hr]
                    simpa using hc3
        · by_cases hb5b : c.b p = 0x5B
          · by_cases hd : depth ≥ c.depth_lim
            · rw [sinkValueAtTokenAux_array_limit ops ext gap empty policy f c p depth k hp hb7b hb5b hd]
              simpa using h
            · cases hcall : ops.beginArray c.sink with
              | mk σ' br =>
                cases br with
                | error e =>
                  rw [sinkValueAtTokenAux_array_begin_fail ops ext gap empty policy f c p depth k σ' e hp hb7b hb5b hd hcall]
                  have hσ' := hpres.beginArray c.sink h (σ', .error e) hcall
                  simpa using hσ'
                | ok u =>
                  have hσ' := hpres.beginArray c.sink h (σ', .ok u) hcall
                  have hAL : P (sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1)).1.sink :=
                    ihArr { c with sink := σ', k := k } (depth + 1) (by simpa using hσ')
                  cases hres : sinkArrayLoopAux ops ext gap empty policy f
                      { c with sink := σ', k := k } (depth + 1) with
                  | mk c3 r =>
                    have hc3 : P c3.sink := by simpa [hres] using hAL
                    by_cases hr : r = swWalkOk
                    · rw [sinkValueAtTokenAux_array_loop_ok ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      simpa using hc3
                    · rw [sinkValueAtTokenAux_array_loop_fail ops ext gap empty policy f c p depth k σ' c3 r hp hb7b hb5b hd hcall hres hr]
                      simpa using hc3
          · by_cases hb22 : c.b p = 0x22
            · rw [sinkValueAtTokenAux_string ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              exact sinkStringValueAtModel_sink ops P hpres ext empty policy c p (c.ep k) c.n h
            · rw [sinkValueAtTokenAux_scalar ops ext gap empty policy f c p depth k hp hb7b hb5b hb22]
              dsimp only
              exact sinkScalarAtModel_sink ops P hpres gap c p (c.ep k) k c.n h
    · -- objectLoop
      intro c depth h
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkObjectLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simpa using h
      · by_cases hcl : c.b (c.ep c.k) = 0x7D
        · cases hcall : ops.endObject c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkObjectLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              have hσ' := hpres.endObject c.sink h (σ', .ok u) hcall
              simpa using hσ'
            | error e =>
              rw [sinkObjectLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              have hσ' := hpres.endObject c.sink h (σ', .error e) hcall
              simpa using hσ'
        · by_cases hq : c.b (c.ep c.k) = 0x22
          · rw [sinkObjectLoopAux_first_key ops ext gap empty policy f c depth hp hcl hq]
            exact ihMem c depth (c.k + 1) (c.ep c.k) h
          · rw [sinkObjectLoopAux_first_bad_quote ops ext gap empty policy f c depth hp hcl hq]
            simpa using h
    · -- objectMember
      intro c depth k quote h
      by_cases hclose : c.ep k ≥ c.n
      · rw [sinkObjectMember_close_ge ops ext gap empty policy f c depth k quote hclose]
        simpa using h
      · generalize hwb : sinkWalkBodyModel ops ext empty policy c quote (c.ep k) true = wb
        have hwbP : P wb.1.sink := by
          have hv := sinkWalkBodyModel_sink ops P hpres ext empty policy c quote (c.ep k) true h
          simpa [hwb] using hv
        by_cases hwbok : wb.2 = swWalkOk
        · by_cases hcolon_ge : wb.1.ep (k + 1) ≥ wb.1.n
          · rw [sinkObjectMember_colon_ge ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge]
            simpa [swWithErr] using hwbP
          · by_cases hcolon_ne : wb.1.b (wb.1.ep (k + 1)) ≠ 0x3A
            · rw [sinkObjectMember_colon_byte ops ext gap empty policy f c depth k quote wb hclose hwb hwbok hcolon_ge hcolon_ne]
              simpa [swWithErr] using hwbP
            · have hcolon_eq : wb.1.b (wb.1.ep (k + 1)) = 0x3A := by
                by_cases hb : wb.1.b (wb.1.ep (k + 1)) = 0x3A
                · exact hb
                · exact absurd hb hcolon_ne
              generalize houtV :
                  sinkValueAtTokenAux ops ext gap empty policy f wb.1
                    (wb.1.ep (k + 2)) depth (k + 3) = outV
              have hVP : P outV.1.sink := by
                have hv := ihV wb.1 (wb.1.ep (k + 2)) depth (k + 3) hwbP
                simpa [houtV] using hv
              by_cases hvalok : outV.2.2 = swWalkOk
              · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
                · rw [sinkObjectMember_after_ge ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge]
                  simpa [swWithErr] using hVP
                · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x7D
                  · cases hcall : ops.endObject outV.1.sink with
                    | mk σ' br =>
                      cases br with
                      | ok u =>
                        rw [sinkObjectMember_after_close_ok ops ext gap empty policy f c depth k quote wb outV σ' hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        have hσ' := hpres.endObject outV.1.sink hVP (σ', .ok u) hcall
                        simpa [swWithSinkK] using hσ'
                      | error e =>
                        rw [sinkObjectMember_after_close_fail ops ext gap empty policy f c depth k quote wb outV σ' e hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hcall]
                        have hσ' := hpres.endObject outV.1.sink hVP (σ', .error e) hcall
                        simpa [swWithSinkError] using hσ'
                  · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
                    · by_cases hnext_bad :
                          outV.1.ep (outV.2.1 + 1) ≥ outV.1.n ∨
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) ≠ 0x22
                      · rw [sinkObjectMember_next_key_refuse ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_bad]
                        simpa [swWithErr] using hVP
                      · have hnext_lt :
                            ¬ outV.1.ep (outV.2.1 + 1) ≥ outV.1.n := by
                          intro hge; exact hnext_bad (Or.inl hge)
                        have hnext_q :
                            outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22 := by
                          by_cases hb : outV.1.b (outV.1.ep (outV.2.1 + 1)) = 0x22
                          · exact hb
                          · exact absurd (Or.inr hb) hnext_bad
                        rw [sinkObjectMember_next_key ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm hnext_lt hnext_q]
                        exact ihMem outV.1 depth (outV.2.1 + 2)
                          (outV.1.ep (outV.2.1 + 1)) hVP
                    · rw [sinkObjectMember_after_bad_comma ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok hafter_ge hafter_cl hafter_cm]
                      simpa [swWithErr] using hVP
              · rw [sinkObjectMember_value_fail ops ext gap empty policy f c depth k quote wb outV hclose hwb hwbok hcolon_ge hcolon_eq houtV hvalok]
                simpa using hVP
        · rw [sinkObjectMember_walkBody_fail ops ext gap empty policy f c depth k quote wb hclose hwb hwbok]
          exact hwbP
    · -- arrayLoop
      intro c depth h
      by_cases hp : c.ep c.k ≥ c.n
      · rw [sinkArrayLoopAux_first_refuse ops ext gap empty policy f c depth hp]
        simpa [swWithErr] using h
      · by_cases hcl : c.b (c.ep c.k) = 0x5D
        · cases hcall : ops.endArray c.sink with
          | mk σ' br =>
            cases br with
            | ok u =>
              rw [sinkArrayLoopAux_first_close_ok ops ext gap empty policy f c depth σ' hp hcl hcall]
              have hσ' := hpres.endArray c.sink h (σ', .ok u) hcall
              simpa [swWithSinkK] using hσ'
            | error e =>
              rw [sinkArrayLoopAux_first_close_fail ops ext gap empty policy f c depth σ' e hp hcl hcall]
              have hσ' := hpres.endArray c.sink h (σ', .error e) hcall
              simpa [swWithSinkError] using hσ'
        · rw [sinkArrayLoopAux_value ops ext gap empty policy f c depth hp hcl]
          exact ihStep c depth c.k h
    · -- arrayStep
      intro c depth k h
      generalize houtV :
          sinkValueAtTokenAux ops ext gap empty policy f c
            (c.ep k) depth (k + 1) = outV
      have hVP : P outV.1.sink := by
        have hv := ihV c (c.ep k) depth (k + 1) h
        simpa [houtV] using hv
      by_cases hvalok : outV.2.2 = swWalkOk
      · by_cases hafter_ge : outV.1.ep outV.2.1 ≥ outV.1.n
        · rw [sinkArrayStepAux_after_ge ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge]
          simpa [swWithErr] using hVP
        · by_cases hafter_cl : outV.1.b (outV.1.ep outV.2.1) = 0x5D
          · cases hcall : ops.endArray outV.1.sink with
            | mk σ' br =>
              cases br with
              | ok u =>
                rw [sinkArrayStepAux_after_close_ok ops ext gap empty policy f c depth k outV σ' houtV hvalok hafter_ge hafter_cl hcall]
                have hσ' := hpres.endArray outV.1.sink hVP (σ', .ok u) hcall
                simpa [swWithSinkK] using hσ'
              | error e =>
                rw [sinkArrayStepAux_after_close_fail ops ext gap empty policy f c depth k outV σ' e houtV hvalok hafter_ge hafter_cl hcall]
                have hσ' := hpres.endArray outV.1.sink hVP (σ', .error e) hcall
                simpa [swWithSinkError] using hσ'
          · by_cases hafter_cm : outV.1.b (outV.1.ep outV.2.1) = 0x2C
            · rw [sinkArrayStepAux_next ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              exact ihStep outV.1 depth (outV.2.1 + 1) hVP
            · rw [sinkArrayStepAux_after_bad_comma ops ext gap empty policy f c depth k outV houtV hvalok hafter_ge hafter_cl hafter_cm]
              simpa [swWithErr] using hVP
      · rw [sinkArrayStepAux_value_fail ops ext gap empty policy f c depth k outV houtV hvalok]
        exact hVP

private theorem sinkParseValueAtAux_sink {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) (hpres : SinkOpsPreserves ops P)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (c : SinkCtx σ) (depth : Nat)
    (h : P c.sink) :
    P (sinkParseValueAtAux ops ext gap empty policy f c depth).1.sink := by
  have hv := (sinkAux_sink_preserve ops P hpres ext gap empty policy f).1
      { c with k := c.k + 1 } (c.ep c.k) depth (c.k + 1) (by simpa using h)
  rw [sinkParseValueAtAux_eq ops ext gap empty policy f c depth]
  dsimp only
  simpa [swWithK] using hv

private theorem sinkWalkAux_sink {σ : Type} (ops : SinkOps σ)
    (P : σ → Prop) (hpres : SinkOpsPreserves ops P)
    (ext : SinkWalkExterns) (gap : SinkGapRecoverOp)
    (empty policy : Bool) (f : Nat) (a : SinkWalkArgs σ) (h : P a.sink) :
    P (sinkWalkAux ops ext gap empty policy f a).1.sink := by
  have hparse : P (sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0).1.sink := by
    exact sinkParseValueAtAux_sink ops P hpres ext gap empty policy f
      (sinkWalkInitialCtx a) 0 (by simpa [sinkWalkInitialCtx] using h)
  cases hres : sinkParseValueAtAux ops ext gap empty policy f
      (sinkWalkInitialCtx a) 0 with
  | mk c1 r =>
    have hc1 : P c1.sink := by simpa [hres] using hparse
    by_cases hr : r = swWalkOk
    · have hparse_ok : sinkParseValueAtAux ops ext gap empty policy f
          (sinkWalkInitialCtx a) 0 = (c1, swWalkOk) := by
        simpa [hr] using hres
      by_cases hnxt : c1.ep c1.k < a.n
      · rw [sinkWalk_trailing ops ext gap empty policy f a c1 hparse_ok hnxt]
        simpa [swWithErr] using hc1
      · rw [sinkWalk_ok ops ext gap empty policy f a c1 hparse_ok hnxt]
        simpa [swWithErr] using hc1
    · rw [sinkWalk_parse_fail ops ext gap empty policy f a c1 r hres hr]
      simpa using hc1

/-! ## Public invariant theorem -/

/-- A receiver predicate preserved by all nine sink methods is preserved by
the complete serializing walk model for arbitrary walk arguments, extern
oracles, gap recovery and comptime flags. -/
theorem sinkWalkModel_sink_invariant
    (ops : SinkOps FusedDomState) (ext : SinkWalkExterns)
    (gap : SinkGapRecoverOp) (P : FusedDomState → Prop)
    (hP : ∀ st, P st →
      (∀ out, ops.beginObject st = out → P out.1) ∧
      (∀ out, ops.beginArray st = out → P out.1) ∧
      (∀ out, ops.endObject st = out → P out.1) ∧
      (∀ out, ops.endArray st = out → P out.1) ∧
      (∀ a b out, ops.key st a b = out → P out.1) ∧
      (∀ a b out, ops.string st a b = out → P out.1) ∧
      (∀ a b out, ops.number st a b = out → P out.1) ∧
      (∀ b out, ops.boolean st b = out → P out.1) ∧
      (∀ out, ops.nullValue st = out → P out.1)) :
    ∀ (empty policy : Bool) (L : Nat) (a : SinkWalkArgs FusedDomState),
      P a.sink →
      P (sinkWalkModel ops ext gap empty policy L a).1.sink := by
  intro empty policy L a h
  let hpres : SinkOpsPreserves ops P :=
    { beginObject := fun st hs out hout => (hP st hs).1 out hout
      beginArray := fun st hs out hout => (hP st hs).2.1 out hout
      endObject := fun st hs out hout => (hP st hs).2.2.1 out hout
      endArray := fun st hs out hout => (hP st hs).2.2.2.1 out hout
      key := fun st hs a b out hout => (hP st hs).2.2.2.2.1 a b out hout
      string := fun st hs a b out hout => (hP st hs).2.2.2.2.2.1 a b out hout
      number := fun st hs a b out hout => (hP st hs).2.2.2.2.2.2.1 a b out hout
      boolean := fun st hs b out hout => (hP st hs).2.2.2.2.2.2.2.1 b out hout
      nullValue := fun st hs out hout => (hP st hs).2.2.2.2.2.2.2.2 out hout }
  unfold sinkWalkModel
  exact sinkWalkAux_sink ops P hpres ext gap empty policy (swWalkFuel L a) a h

end Zjson.ParserProof.FusedRefinement
