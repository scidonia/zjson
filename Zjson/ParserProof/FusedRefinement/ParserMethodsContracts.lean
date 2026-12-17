/-
Contracts for the parser method source semantics in `ParserMethodsModel`.

The main results are:

* `runParserMethod_spec`: for a `ParserOpsWellBehaved` oracle and the
  linear fuel bound `2*(n-i+1) + offset`, every method returns an outcome with
  the document/length/cache-on/refusal frame, strictly advances the cursor on
  success, keeps it within the document on error, and never exhausts fuel;
* `parseValueHere_source_contract`, `parseArray_source_contract`,
  `parseObject_source_contract`, `parserRun_source_contract`: the public
  entry points with the source fuel bounds and their method-frame contracts;
* non-vacuity witnesses constructing concrete runs and refusal paths in
  `ParserPrereqWitnesses`.
-/
import Zjson.ParserProof.FusedRefinement.ParserMethodsModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Frame lemmas for concrete sink calls -/

theorem sinkBeginCall_doc (isObject : Bool) (s : ParserState) :
    (sinkBeginCall isObject s).1.doc = s.doc := by
  unfold sinkBeginCall
  split <;> rfl

theorem sinkBeginCall_n (isObject : Bool) (s : ParserState) :
    (sinkBeginCall isObject s).1.n = s.n := by
  unfold sinkBeginCall
  split <;> rfl

theorem sinkBeginCall_i (isObject : Bool) (s : ParserState) :
    (sinkBeginCall isObject s).1.i = s.i := by
  unfold sinkBeginCall
  split <;> rfl

theorem sinkBeginCall_cacheOn (isObject : Bool) (s : ParserState) :
    (sinkBeginCall isObject s).1.cacheOn = s.cacheOn := by
  unfold sinkBeginCall
  split <;> rfl

theorem sinkBeginCall_refusal (isObject : Bool) (s : ParserState) :
    (sinkBeginCall isObject s).1.refusal = s.refusal := by
  unfold sinkBeginCall
  split <;> rfl

theorem sinkBeginCall_frame_all (isObject : Bool) (s : ParserState) :
    (sinkBeginCall isObject s).1.doc = s.doc ∧
    (sinkBeginCall isObject s).1.n = s.n ∧
    (sinkBeginCall isObject s).1.i = s.i ∧
    (sinkBeginCall isObject s).1.cacheOn = s.cacheOn ∧
    (sinkBeginCall isObject s).1.refusal = s.refusal := by
  exact ⟨sinkBeginCall_doc isObject s, sinkBeginCall_n isObject s,
    sinkBeginCall_i isObject s, sinkBeginCall_cacheOn isObject s,
    sinkBeginCall_refusal isObject s⟩

theorem sinkPushBuiltCall_doc (A : AllocOp) (E : Env) (s : ParserState)
    (built : Except Fail ObjId) :
    (sinkPushBuiltCall A E s built).1.doc = s.doc := by
  unfold sinkPushBuiltCall
  split <;> rfl

theorem sinkPushBuiltCall_n (A : AllocOp) (E : Env) (s : ParserState)
    (built : Except Fail ObjId) :
    (sinkPushBuiltCall A E s built).1.n = s.n := by
  unfold sinkPushBuiltCall
  split <;> rfl

theorem sinkPushBuiltCall_i (A : AllocOp) (E : Env) (s : ParserState)
    (built : Except Fail ObjId) :
    (sinkPushBuiltCall A E s built).1.i = s.i := by
  unfold sinkPushBuiltCall
  split <;> rfl

theorem sinkPushBuiltCall_cacheOn (A : AllocOp) (E : Env) (s : ParserState)
    (built : Except Fail ObjId) :
    (sinkPushBuiltCall A E s built).1.cacheOn = s.cacheOn := by
  unfold sinkPushBuiltCall
  split <;> rfl

theorem sinkPushBuiltCall_refusal (A : AllocOp) (E : Env) (s : ParserState)
    (built : Except Fail ObjId) :
    (sinkPushBuiltCall A E s built).1.refusal = s.refusal := by
  unfold sinkPushBuiltCall
  split <;> rfl

theorem sinkPushCachedCall_doc (A : AllocOp) (s : ParserState) (obj : ObjId) :
    (sinkPushCachedCall A s obj).1.doc = s.doc := by
  unfold sinkPushCachedCall
  split <;> rfl

theorem sinkPushCachedCall_n (A : AllocOp) (s : ParserState) (obj : ObjId) :
    (sinkPushCachedCall A s obj).1.n = s.n := by
  unfold sinkPushCachedCall
  split <;> rfl

theorem sinkPushCachedCall_i (A : AllocOp) (s : ParserState) (obj : ObjId) :
    (sinkPushCachedCall A s obj).1.i = s.i := by
  unfold sinkPushCachedCall
  split <;> rfl

theorem sinkPushCachedCall_cacheOn (A : AllocOp) (s : ParserState) (obj : ObjId) :
    (sinkPushCachedCall A s obj).1.cacheOn = s.cacheOn := by
  unfold sinkPushCachedCall
  split <;> rfl

theorem sinkPushCachedCall_refusal (A : AllocOp) (s : ParserState) (obj : ObjId) :
    (sinkPushCachedCall A s obj).1.refusal = s.refusal := by
  unfold sinkPushCachedCall
  split <;> rfl

theorem pushBuiltDom_frame (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (isDict : Bool) (s : ParserState) :
    (pushBuiltDom ops A E isDict s).1.doc = s.doc ∧
    (pushBuiltDom ops A E isDict s).1.n = s.n ∧
    (pushBuiltDom ops A E isDict s).1.i = s.i ∧
    (pushBuiltDom ops A E isDict s).1.refusal = s.refusal ∧
    (pushBuiltDom ops A E isDict s).1.sawHigh = s.sawHigh ∧
    (pushBuiltDom ops A E isDict s).1.cacheOn = s.cacheOn ∧
    (pushBuiltDom ops A E isDict s).1.keyCache = s.keyCache := by
  unfold pushBuiltDom
  cases isDict with
  | true =>
      rcases hnew : ops.newEmptyDict s with ⟨s1, built⟩
      have hf := hwell.newEmptyDict_frame s s1 built hnew
      rcases hf with ⟨hd, hn, hi, href, hsh, hco, hkc⟩
      simp only [hnew]
      unfold sinkPushBuiltCall
      split <;> simp [hd, hn, hi, href, hsh, hco, hkc]
  | false =>
      rcases hnew : ops.newEmptyList s with ⟨s1, built⟩
      have hf := hwell.newEmptyList_frame s s1 built hnew
      rcases hf with ⟨hd, hn, hi, href, hsh, hco, hkc⟩
      simp only [hnew]
      unfold sinkPushBuiltCall
      split <;> simp [hd, hn, hi, href, hsh, hco, hkc]

theorem applyEndResult_frame (s : ParserState) (out : FusedEndResult) :
    (applyEndResult s out).state.doc = s.doc ∧
    (applyEndResult s out).state.n = s.n ∧
    (applyEndResult s out).state.i = s.i ∧
    (applyEndResult s out).state.refusal = s.refusal ∧
    (applyEndResult s out).state.sawHigh = s.sawHigh ∧
    (applyEndResult s out).state.cacheOn = s.cacheOn ∧
    (applyEndResult s out).state.keyCache = s.keyCache := by
  cases out <;> simp [applyEndResult, ScanOutcome.state]

theorem applyEndResult_helper {s s2 : ParserState} {out : FusedEndResult}
    (hd : s2.doc = s.doc) (hn : s2.n = s.n) (hprog : s.i < s2.i)
    (hbound : s2.i ≤ s.n) (hco : s2.cacheOn = s.cacheOn)
    (href : s2.refusal = s.refusal) :
    HelperOutcomeSpec s (applyEndResult s2 out) := by
  unfold HelperOutcomeSpec
  cases out with
  | ok st' m' =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change s2.doc = s.doc; exact hd
      · change s2.n = s.n; exact hn
      · change s2.cacheOn = s.cacheOn; exact hco
      · change s.i < s2.i ∧ s2.i ≤ s.n ∧ s2.refusal = s.refusal
        exact ⟨hprog, hbound, href⟩
  | error e st' m' =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · change s2.doc = s.doc; exact hd
      · change s2.n = s.n; exact hn
      · change s2.cacheOn = s.cacheOn; exact hco
      · change s2.i ≤ s.n
        exact hbound

theorem HelperOutcomeSpec.error_of_frame {s t : ParserState} {e : ScanError}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (hi : t.i ≤ s.n) : HelperOutcomeSpec s (.error t e) := by
  unfold HelperOutcomeSpec
  dsimp only
  exact ⟨hd, hn, hco, hi⟩

theorem HelperOutcomeSpec.ok_of_frame {s t : ParserState}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (hprog : s.i < t.i) (hbound : t.i ≤ s.n)
    (href : t.refusal = s.refusal) : HelperOutcomeSpec s (.ok t) := by
  unfold HelperOutcomeSpec
  dsimp only
  exact ⟨hd, hn, hco, hprog, hbound, href⟩

theorem HelperOutcomeSpec.of_prefix {s s0 : ParserState}
    {r : ScanOutcome ParserState}
    (hd : s0.doc = s.doc) (hn : s0.n = s.n) (hco : s0.cacheOn = s.cacheOn)
    (href : s0.refusal = s.refusal) (hlt : s.i < s0.i)
    (h : HelperOutcomeSpec s0 r) : HelperOutcomeSpec s r := by
  unfold HelperOutcomeSpec at h ⊢
  rcases h with ⟨hdoc, hn2, hco2, hm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdoc, hd]
  · rw [hn2, hn]
  · rw [hco2, hco]
  · cases r with
    | ok s' =>
        dsimp only at hm ⊢
        refine ⟨?_, ?_, ?_⟩
        · exact Nat.lt_trans hlt hm.1
        · exact hn ▸ hm.2.1
        · exact hm.2.2.trans href
    | error s' e =>
        dsimp only at hm ⊢
        exact hn ▸ hm
    | outOfFuel s' => exact hm

theorem HelperOutcomeSpec.of_ok_prefix {s s1 : ParserState}
    {r : ScanOutcome ParserState}
    (hv : HelperOutcomeSpec s (.ok s1)) (h : HelperOutcomeSpec s1 r) :
    HelperOutcomeSpec s r := by
  unfold HelperOutcomeSpec at hv
  rcases hv with ⟨hd, hn, hco, hprog, hbound, href⟩
  exact HelperOutcomeSpec.of_prefix hd hn hco href hprog h

theorem failCallOutcome_helperSpec {s s_in : ParserState}
    {call : ParserState × Except Fail Unit}
    (hd : s_in.doc = s.doc) (hn : s_in.n = s.n) (hco : s_in.cacheOn = s.cacheOn)
    (hs : s.i < s_in.i) (hb : s_in.i ≤ s.n) (href : s_in.refusal = s.refusal)
    (hcd : call.1.doc = s_in.doc) (hcn : call.1.n = s_in.n)
    (hci : call.1.i = s_in.i) (hcc : call.1.cacheOn = s_in.cacheOn)
    (hcr : call.2 = .ok () → call.1.refusal = s_in.refusal) :
    HelperOutcomeSpec s (failCallOutcome call) := by
  cases h2 : call.2 with
  | ok u =>
      cases u
      have hrefc : call.1.refusal = s_in.refusal := hcr h2
      unfold failCallOutcome
      rw [h2]
      dsimp only
      refine HelperOutcomeSpec.ok_of_frame (s := s) (t := call.1)
        (hcd.trans hd) (hcn.trans hn) (hcc.trans hco) ?_ ?_ ?_
      · rw [hci]; exact hs
      · rw [hci]; exact hb
      · exact hrefc.trans href
  | error e =>
      unfold failCallOutcome
      rw [h2]
      dsimp only
      refine HelperOutcomeSpec.error_of_frame (s := s) (t := call.1)
        (hcd.trans hd) (hcn.trans hn) (hcc.trans hco) ?_
      · rw [hci]; exact hb

theorem pushBuiltDom_failCall_spec_at (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (isDict : Bool) {s : ParserState}
    (j : Nat) (hpos : 0 < j) (hbound : s.i + j ≤ s.n) :
    HelperOutcomeSpec s
      (failCallOutcome (pushBuiltDom ops A E isDict { s with i := s.i + j })) := by
  have hframe := pushBuiltDom_frame ops A E hwell isDict
    { s with i := s.i + j }
  rcases hframe with ⟨hd, hn, hi, href, hsh, hco, hkc⟩
  refine failCallOutcome_helperSpec (s := s)
    (s_in := { s with i := s.i + j })
    (call := pushBuiltDom ops A E isDict { s with i := s.i + j })
    ?_ ?_ ?_ ?_ ?_ ?_ hd hn hi hco ?_
  · rfl
  · rfl
  · rfl
  · change s.i < s.i + j; omega
  · exact hbound
  · rfl
  · intro _; exact href

theorem pushBuiltDom_failCall_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (isDict : Bool) {s : ParserState}
    (hbound : s.i + 2 ≤ s.n) :
    HelperOutcomeSpec s
      (failCallOutcome (pushBuiltDom ops A E isDict { s with i := s.i + 2 })) :=
  pushBuiltDom_failCall_spec_at ops A E hwell isDict 2 (by decide) hbound

theorem tryFailCall_step_helper {s s0 : ParserState}
    {call : ParserState → ParserState × Except Fail Unit}
    {k : ParserState → ScanOutcome ParserState}
    (hd : s0.doc = s.doc) (hn : s0.n = s.n) (hco : s0.cacheOn = s.cacheOn)
    (href : s0.refusal = s.refusal) (hprog0 : s.i < s0.i)
    (hbound0 : s0.i ≤ s.n)
    (hcall_frame : ∀ r, call s0 = r →
      r.1.doc = s0.doc ∧ r.1.n = s0.n ∧ r.1.i = s0.i ∧
      r.1.cacheOn = s0.cacheOn ∧ r.1.refusal = s0.refusal)
    (hk : ∀ s1, call s0 = (s1, .ok ()) →
      HelperOutcomeSpec s0 (k s1)) :
    HelperOutcomeSpec s (tryFailCall call k s0) := by
  unfold tryFailCall
  cases h2 : call s0 with
  | mk s1 res =>
      cases res with
      | ok u =>
          cases u
          refine HelperOutcomeSpec.of_prefix (s := s) (s0 := s0)
            hd hn hco href hprog0 ?_
          exact hk s1 h2
      | error e =>
          have hcf := hcall_frame (s1, .error e) h2
          refine HelperOutcomeSpec.error_of_frame (s := s) (t := s1)
            ?_ ?_ ?_ ?_
          · exact hcf.1.trans hd
          · exact hcf.2.1.trans hn
          · exact hcf.2.2.2.1.trans hco
          · rw [hcf.2.2.1]
            exact hbound0

theorem parserFailDepthSource_helper_of_frame {s t : ParserState}
    {offset : Nat}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (hi : t.i ≤ s.n) :
    HelperOutcomeSpec s
      (returnErrorOutcome (parserFailDepthSource t offset)) := by
  dsimp only [returnErrorOutcome, parserFailDepthSource]
  exact HelperOutcomeSpec.error_of_frame (s := s)
    (t := { t with refusal :=
      { reason := sinkReasonDepthExceeded, offset := offset, depth := true } })
    hd hn hco hi

theorem parserFailSource_helper_of_frame {s t : ParserState}
    {reason offset : Nat}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (hi : t.i ≤ s.n) :
    HelperOutcomeSpec s
      (returnErrorOutcome (parserFailSource t reason offset)) := by
  dsimp only [returnErrorOutcome, parserFailSource]
  exact HelperOutcomeSpec.error_of_frame (s := s)
    (t := { t with refusal :=
      { reason := reason, offset := offset, depth := false } })
    hd hn hco hi

theorem skipWs_continue_spec {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) (hlt : s.i < s.n) :
    let s2 := parserSkipWs { s with i := s.i + 1 }
    s2.doc = s.doc ∧ s2.n = s.n ∧ s.i < s2.i ∧ s2.i ≤ s.n ∧
    s2.cacheOn = s.cacheOn ∧ s2.refusal = s.refusal := by
  let s1 : ParserState := { s with i := s.i + 1 }
  have h1shape : s1.n = s1.doc.size := by
    change s.n = s.doc.size
    exact hshape
  have h1i : s1.i ≤ s1.n := by
    change s.i + 1 ≤ s.n
    exact Nat.succ_le_of_lt hlt
  have hframe := parserSkipWs_frame s1
  have hge := parserSkipWs_i_ge s1
  have hle := parserSkipWs_i_le_n h1shape h1i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (parserSkipWs s1).doc = s.doc
    rw [hframe.1]
  · change (parserSkipWs s1).n = s.n
    rw [hframe.2.1]
  · change s.i < (parserSkipWs s1).i
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s.i) hge
  · change (parserSkipWs s1).i ≤ s.n
    exact hle
  · change (parserSkipWs s1).cacheOn = s.cacheOn
    rw [hframe.2.2.2.2.2.2.1]
  · change (parserSkipWs s1).refusal = s.refusal
    rw [hframe.2.2.2.2.2.1]

theorem openState_spec {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) (hlt : s.i < s.n) :
    let s1 := openState s
    s1.doc = s.doc ∧ s1.n = s.n ∧ s.i < s1.i ∧ s1.i ≤ s.n ∧
    s1.cacheOn = s.cacheOn ∧ s1.refusal = s.refusal ∧
    s1.n = s1.doc.size := by
  unfold openState
  have h := skipWs_continue_spec (s := s) hshape hi hlt
  rcases h with ⟨hd, hn, hprog, hbound, hco, href⟩
  refine ⟨hd, hn, hprog, hbound, hco, href, ?_⟩
  exact hn.trans (hshape.trans (congrArg ByteArray.size hd.symm))

def TailSpec (s : ParserState) : LoopStep → Prop
  | .cont s' =>
      s'.doc = s.doc ∧ s'.n = s.n ∧ s.i < s'.i ∧ s'.i ≤ s.n ∧
        s'.cacheOn = s.cacheOn ∧ s'.refusal = s.refusal
  | .finish out => HelperOutcomeSpec s out

/-! ## Helper specs for the object key and colon phases -/

theorem HelperOutcomeSpec.of_frame {s t : ParserState}
    {r : ScanOutcome ParserState}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hi : t.i = s.i)
    (hco : t.cacheOn = s.cacheOn) (href : t.refusal = s.refusal)
    (h : HelperOutcomeSpec t r) : HelperOutcomeSpec s r := by
  unfold HelperOutcomeSpec at h ⊢
  rcases h with ⟨hdoc, hn2, hco2, hm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hd]; exact hdoc
  · rw [← hn]; exact hn2
  · rw [← hco]; exact hco2
  · cases r with
    | ok s' =>
        dsimp only at hm ⊢
        rw [← hi, ← hn, ← href]
        exact hm
    | error s' e =>
        dsimp only at hm ⊢
        rw [← hn]
        exact hm
    | outOfFuel s' => exact hm

theorem parseObjectKey_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    HelperOutcomeSpec s (parseObjectKey ops A s) := by
  unfold parseObjectKey
  by_cases hcond : s.keyCache.enabled ∧ s.i + 2 < s.n ∧
      s.doc[s.i]? = some 0x22 ∧ s.doc[s.i + 2]? = some 0x22
  · rw [if_pos hcond]
    cases hb : s.doc[s.i + 1]? with
    | none =>
        dsimp only
        have hsp := hwell.parseString_spec s true (ops.parseString s true) hi rfl
        exact hsp
    | some kc =>
        dsimp only
        by_cases hkc : 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧
            kc ≠ 0x22 ∧ kc ≠ 0x5C
        · rw [if_pos hkc]
          let lookup := keyCacheLookup s.keyCache [kc] 1
          let s_lookup : ParserState := { s with keyCache := lookup.2 }
          cases hlook : lookup.1 with
          | none =>
              dsimp only [s_lookup, lookup] at hlook ⊢
              -- parseString on s_lookup, whose control frame equals s
              have hsp := hwell.parseString_spec s_lookup true
                (ops.parseString s_lookup true) hi rfl
              exact HelperOutcomeSpec.of_frame (s := s) (t := s_lookup)
                (r := ops.parseString s_lookup true) rfl rfl rfl rfl rfl hsp
          | some key =>
              dsimp only [s_lookup, lookup] at hlook ⊢
              let pushed := sinkPushCachedCall A s_lookup key
              cases hp : pushed.2 with
              | ok u =>
                  dsimp only
                  have hdoc1 : pushed.1.doc = s.doc :=
                    (sinkPushCachedCall_doc A s_lookup key).trans rfl
                  have hn1 : pushed.1.n = s.n :=
                    (sinkPushCachedCall_n A s_lookup key).trans rfl
                  have hi1 : pushed.1.i = s.i :=
                    (sinkPushCachedCall_i A s_lookup key).trans rfl
                  have hco1 : pushed.1.cacheOn = s.cacheOn :=
                    (sinkPushCachedCall_cacheOn A s_lookup key).trans rfl
                  have href1 : pushed.1.refusal = s.refusal :=
                    (sinkPushCachedCall_refusal A s_lookup key).trans rfl
                  by_cases hcache : parserCacheUsable pushed.1
                  · rw [if_pos hcache]
                    have hrk := parserRememberKey_frame A pushed.1 [kc] 1 key
                    rcases hrk with ⟨hdk, hnk, hik, hshk, hrefk, hcok, hkck⟩
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · change (parserRememberKey A pushed.1 [kc] 1 key).doc = s.doc
                      rw [hdk, hdoc1]
                    · change (parserRememberKey A pushed.1 [kc] 1 key).n = s.n
                      rw [hnk, hn1]
                    · change (parserRememberKey A pushed.1 [kc] 1 key).cacheOn =
                          s.cacheOn
                      rw [hcok, hco1]
                    · dsimp only
                      refine ⟨by omega, by have := hcond.2.1; omega, ?_⟩
                      rw [hrefk, href1]
                  · rw [if_neg hcache]
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · change pushed.1.doc = s.doc; exact hdoc1
                    · change pushed.1.n = s.n; exact hn1
                    · change pushed.1.cacheOn = s.cacheOn; exact hco1
                    · dsimp only
                      exact ⟨by omega, by have := hcond.2.1; omega, href1⟩
              | error e =>
                  dsimp only
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · change pushed.1.doc = s.doc
                    exact (sinkPushCachedCall_doc A s_lookup key).trans rfl
                  · change pushed.1.n = s.n
                    exact (sinkPushCachedCall_n A s_lookup key).trans rfl
                  · change pushed.1.cacheOn = s.cacheOn
                    exact (sinkPushCachedCall_cacheOn A s_lookup key).trans rfl
                  · change pushed.1.i ≤ s.n
                    rw [sinkPushCachedCall_i]
                    exact hi
        · rw [if_neg hkc]
          have hsp := hwell.parseString_spec s true (ops.parseString s true) hi rfl
          exact hsp
  · rw [if_neg hcond]
    have hsp := hwell.parseString_spec s true (ops.parseString s true) hi rfl
    exact hsp

theorem parseObjectColon_spec {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    HelperOutcomeSpec s (parseObjectColon s) := by
  unfold parseObjectColon
  by_cases hcond : s.i < s.n ∧ s.doc[s.i]? = some 0x3A
  · rw [if_pos hcond]
    refine ⟨rfl, rfl, rfl, ?_⟩
    change s.i < s.i + 1 ∧ s.i + 1 ≤ s.n ∧ s.refusal = s.refusal
    exact ⟨Nat.lt_succ_self s.i, by have := hcond.1; omega, rfl⟩
  · rw [if_neg hcond]
    let s_ws := parserSkipWs s
    have hframe := parserSkipWs_frame s
    rcases hframe with ⟨hdoc, hn, - , -, hsh, href, hco, hkc⟩
    have hle := parserSkipWs_i_le_n hshape hi
    have hge := parserSkipWs_i_ge s
    by_cases hslow : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x3A
    · rw [if_pos hslow]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change s_ws.doc = s.doc; exact hdoc
      · change s_ws.n = s.n; exact hn
      · change s_ws.cacheOn = s.cacheOn; exact hco
      · change s.i < s_ws.i + 1 ∧ s_ws.i + 1 ≤ s.n ∧
          s_ws.refusal = s.refusal
        have hltn : s_ws.i < s.n := by rw [← hn]; exact hslow.1
        exact ⟨Nat.lt_succ_of_le hge, Nat.succ_le_of_lt hltn, href⟩
    · rw [if_neg hslow]
      dsimp only [returnErrorOutcome, parserFailSource]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change s_ws.doc = s.doc; exact hdoc
      · change s_ws.n = s.n; exact hn
      · change s_ws.cacheOn = s.cacheOn; exact hco
      · change s_ws.i ≤ s.n; exact hle

theorem arraySlowTail_spec (ops : ParserOps) {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    TailSpec s (arraySlowTail ops s) := by
  unfold arraySlowTail
  let s_ws := parserSkipWs s
  have hframe := parserSkipWs_frame s
  rcases hframe with ⟨hd, hn, -, -, -, href, hco, -⟩
  have hws_shape : s_ws.n = s_ws.doc.size := by
    change (parserSkipWs s).n = (parserSkipWs s).doc.size
    rw [hn, hd, hshape]
  have hws_le_n : s_ws.i ≤ s.n := parserSkipWs_i_le_n hshape hi
  have hws_hi : s_ws.i ≤ s_ws.n := by rw [hn]; exact hws_le_n
  have hge : s.i ≤ s_ws.i := parserSkipWs_i_ge s
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x5D
  · rw [if_pos hclose]
    dsimp only [TailSpec]
    have hltn : s_ws.i < s.n := by rw [← hn]; exact hclose.1
    have hprog : s.i < s_ws.i + 1 :=
      Nat.lt_of_le_of_lt hge (Nat.lt_succ_self s_ws.i)
    have hbound : s_ws.i + 1 ≤ s.n := Nat.succ_le_of_lt hltn
    refine applyEndResult_helper (s := s) (s2 := { s_ws with i := s_ws.i + 1 })
      (out := ops.endArray { s_ws with i := s_ws.i + 1 }) ?_ ?_ ?_ ?_ ?_ ?_
    · change s_ws.doc = s.doc; exact hd
    · change s_ws.n = s.n; exact hn
    · change s.i < s_ws.i + 1; exact hprog
    · change s_ws.i + 1 ≤ s.n; exact hbound
    · change s_ws.cacheOn = s.cacheOn; exact hco
    · change s_ws.refusal = s.refusal; exact href
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      dsimp only [TailSpec]
      have hspec := skipWs_continue_spec (s := s_ws) hws_shape hws_hi hcomma.1
      rcases hspec with ⟨hd2, hn2, hprog2, hbound2, hco2, href2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (parserSkipWs { s_ws with i := s_ws.i + 1 }).doc = s.doc
        rw [hd2]; exact hd
      · change (parserSkipWs { s_ws with i := s_ws.i + 1 }).n = s.n
        rw [hn2]; exact hn
      · change s.i < (parserSkipWs { s_ws with i := s_ws.i + 1 }).i
        exact Nat.lt_of_le_of_lt hge hprog2
      · change (parserSkipWs { s_ws with i := s_ws.i + 1 }).i ≤ s.n
        have hle2 : (parserSkipWs { s_ws with i := s_ws.i + 1 }).i ≤ s_ws.n :=
          hbound2
        exact hn ▸ hle2
      · change (parserSkipWs { s_ws with i := s_ws.i + 1 }).cacheOn = s.cacheOn
        rw [hco2]; exact hco
      · change (parserSkipWs { s_ws with i := s_ws.i + 1 }).refusal = s.refusal
        rw [href2]; exact href
    · rw [if_neg hcomma]
      dsimp only [TailSpec, s_ws]
      exact parserFailSource_helper_of_frame (s := s) (t := s_ws)
        hd hn hco hws_le_n

theorem arrayTailChoice_spec (ops : ParserOps) {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    TailSpec s (arrayTailChoice ops s) := by
  unfold arrayTailChoice
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x5D
  · rw [if_pos hclose]
    dsimp only [TailSpec]
    have hlt : s.i < s.n := hclose.1
    refine applyEndResult_helper (s := s) (s2 := { s with i := s.i + 1 })
      (out := ops.endArray { s with i := s.i + 1 }) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | exact Nat.lt_succ_self s.i | exact Nat.succ_le_of_lt hlt
  · rw [if_neg hclose]
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma]
      exact skipWs_continue_spec (s := s) hshape hi hcomma.1
    · rw [if_neg hcomma]
      exact arraySlowTail_spec ops hshape hi

theorem objectSlowTail_spec (ops : ParserOps) {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    TailSpec s (objectSlowTail ops s) := by
  unfold objectSlowTail
  let s_ws := parserSkipWs s
  have hframe := parserSkipWs_frame s
  rcases hframe with ⟨hd, hn, -, -, -, href, hco, -⟩
  have hws_shape : s_ws.n = s_ws.doc.size := by
    change (parserSkipWs s).n = (parserSkipWs s).doc.size
    rw [hn, hd, hshape]
  have hws_le_n : s_ws.i ≤ s.n := parserSkipWs_i_le_n hshape hi
  have hws_hi : s_ws.i ≤ s_ws.n := by rw [hn]; exact hws_le_n
  have hge : s.i ≤ s_ws.i := parserSkipWs_i_ge s
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x7D
  · rw [if_pos hclose]
    dsimp only [TailSpec]
    have hltn : s_ws.i < s.n := by rw [← hn]; exact hclose.1
    have hprog : s.i < s_ws.i + 1 :=
      Nat.lt_of_le_of_lt hge (Nat.lt_succ_self s_ws.i)
    have hbound : s_ws.i + 1 ≤ s.n := Nat.succ_le_of_lt hltn
    refine applyEndResult_helper (s := s) (s2 := { s_ws with i := s_ws.i + 1 })
      (out := ops.endObject { s_ws with i := s_ws.i + 1 }) ?_ ?_ ?_ ?_ ?_ ?_
    · change s_ws.doc = s.doc; exact hd
    · change s_ws.n = s.n; exact hn
    · change s.i < s_ws.i + 1; exact hprog
    · change s_ws.i + 1 ≤ s.n; exact hbound
    · change s_ws.cacheOn = s.cacheOn; exact hco
    · change s_ws.refusal = s.refusal; exact href
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      dsimp only [TailSpec]
      let s2 := parserSkipWs { s_ws with i := s_ws.i + 1 }
      have hspec := skipWs_continue_spec (s := s_ws) hws_shape hws_hi hcomma.1
      rcases hspec with ⟨hd2, hn2, hprog2, hbound2, hco2, href2⟩
      have hdoc2 : s2.doc = s.doc := hd2.trans hd
      have hn2' : s2.n = s.n := hn2.trans hn
      have hco2' : s2.cacheOn = s.cacheOn := hco2.trans hco
      have href2' : s2.refusal = s.refusal := href2.trans href
      have hlt2 : s.i < s2.i := Nat.lt_of_le_of_lt hge hprog2
      have hb2 : s2.i ≤ s.n := by
        change (parserSkipWs { s_ws with i := s_ws.i + 1 }).i ≤ s.n
        exact hn ▸ hbound2
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        exact ⟨hdoc2, hn2', hlt2, hb2, hco2', href2'⟩
      · rw [if_neg hq]
        exact parserFailSource_helper_of_frame (s := s) (t := s2)
          hdoc2 hn2' hco2' hb2
    · rw [if_neg hcomma]
      dsimp only [TailSpec, s_ws]
      exact parserFailSource_helper_of_frame (s := s) (t := s_ws)
        hd hn hco hws_le_n

theorem objectTailChoice_spec (ops : ParserOps) {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    TailSpec s (objectTailChoice ops s) := by
  unfold objectTailChoice
  by_cases hclose : s.i < s.n ∧ s.doc[s.i]? = some 0x7D
  · rw [if_pos hclose]
    dsimp only [TailSpec]
    have hlt : s.i < s.n := hclose.1
    refine applyEndResult_helper (s := s) (s2 := { s with i := s.i + 1 })
      (out := ops.endObject { s with i := s.i + 1 }) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | rfl | exact Nat.lt_succ_self s.i | exact Nat.succ_le_of_lt hlt
  · rw [if_neg hclose]
    by_cases hcomma : s.i < s.n ∧ s.doc[s.i]? = some 0x2C
    · rw [if_pos hcomma]
      dsimp only [TailSpec]
      let s2 := parserSkipWs { s with i := s.i + 1 }
      have hspec := skipWs_continue_spec (s := s) hshape hi hcomma.1
      rcases hspec with ⟨hd2, hn2, hprog2, hbound2, hco2, href2⟩
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        exact ⟨hd2, hn2, hprog2, hbound2, hco2, href2⟩
      · rw [if_neg hq]
        exact parserFailSource_helper_of_frame (s := s) (t := s2)
          hd2 hn2 hco2 hbound2
    · rw [if_neg hcomma]
      exact objectSlowTail_spec ops hshape hi

/-! ## Method index, step induction and public contracts -/

inductive ParserMethod where
  | valueHere
  | arrayAux
  | arrayLoop
  | objectAux
  | objectLoop
deriving Repr, DecidableEq

def methodFuelOffset : ParserMethod → Nat
  | .valueHere => 1
  | .arrayAux => 0
  | .arrayLoop => 1
  | .objectAux => 0
  | .objectLoop => 1

def methodPre (m : ParserMethod) (s : ParserState) : Prop :=
  s.n = s.doc.size ∧
    match m with
    | .arrayAux => s.i < s.n
    | .objectAux => s.i < s.n
    | _ => s.i ≤ s.n

def runParserMethod (m : ParserMethod) (ops : ParserOps) (A : AllocOp) (E : Env)
    (fuel depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  match m with
  | .valueHere => parseValueHereAux ops A E fuel depth s
  | .arrayAux => parseArrayAux ops A E fuel depth s
  | .arrayLoop => parseArrayLoop ops A E fuel depth s
  | .objectAux => parseObjectAux ops A E fuel depth s
  | .objectLoop => parseObjectLoop ops A E fuel depth s

abbrev StepIH (ops : ParserOps) (A : AllocOp) (E : Env) (fuel : Nat) : Prop :=
  ∀ (m : ParserMethod) (depth : Nat) (s : ParserState),
    methodPre m s →
    2 * (s.n - s.i + 1) + methodFuelOffset m ≤ fuel →
    HelperOutcomeSpec s (runParserMethod m ops A E fuel depth s)

theorem valueHere_step_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (f depth : Nat) (s : ParserState)
    (ih : StepIH ops A E f)
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .valueHere ≤ f + 1) :
    HelperOutcomeSpec s (parseValueHereAux ops A E (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hf : 2 * (s.n - s.i + 1) ≤ f := by omega
  simp only [parseValueHereAux]
  by_cases hge : s.i ≥ s.n
  · rw [if_pos hge]
    exact parserFailSource_helper_of_frame (s := s) (t := s) rfl rfl rfl hi
  · rw [if_neg hge]
    have hlt : s.i < s.n := by omega
    have hpreObj : methodPre .objectAux s := ⟨hshape, hlt⟩
    have hpreArr : methodPre .arrayAux s := ⟨hshape, hlt⟩
    cases hb : s.doc[s.i]? with
    | none =>
        dsimp only
        exact parserFailSource_helper_of_frame (s := s) (t := s)
          rfl rfl rfl hi
    | some b =>
        dsimp only
        by_cases h7b : b = 0x7B
        · subst h7b
          by_cases hdepth : depth ≥ sinkMaxDepth
          · rw [if_pos hdepth]
            exact parserFailDepthSource_helper_of_frame (s := s) (t := s)
              rfl rfl rfl hi
          · rw [if_neg hdepth]
            by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
            · rw [if_pos hempty]
              apply pushBuiltDom_failCall_spec ops A E hwell true
              have := hempty.1
              omega
            · rw [if_neg hempty]
              exact ih .objectAux depth s hpreObj (by simp [methodFuelOffset]; omega)
        · rw [if_neg h7b]
          by_cases h5b : b = 0x5B
          · subst h5b
            by_cases hdepth : depth ≥ sinkMaxDepth
            · rw [if_pos hdepth]
              exact parserFailDepthSource_helper_of_frame (s := s) (t := s)
                rfl rfl rfl hi
            · rw [if_neg hdepth]
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
              · rw [if_pos hempty]
                apply pushBuiltDom_failCall_spec ops A E hwell false
                have := hempty.1
                omega
              · rw [if_neg hempty]
                exact ih .arrayAux depth s hpreArr
                  (by simp [methodFuelOffset]; omega)
          · rw [if_neg h5b]
            by_cases hq : b = 0x22
            · subst hq
              exact hwell.parseString_spec s false (ops.parseString s false) hi rfl
            · rw [if_neg hq]
              by_cases hdash : b = 0x2D
              · subst hdash
                exact hwell.parseNumber_spec s (ops.parseNumber s) hi rfl
              · rw [if_neg hdash]
                by_cases hdig : 0x30 ≤ b ∧ b ≤ 0x39
                · rw [if_pos hdig]
                  exact hwell.parseNumber_spec s (ops.parseNumber s) hi rfl
                · rw [if_neg hdig]
                  by_cases hlit : b = 0x74 ∨ b = 0x66 ∨ b = 0x6E
                  · rw [if_pos hlit]
                    exact hwell.parseLiteral_spec s (ops.parseLiteral s) hi rfl
                  · rw [if_neg hlit]
                    exact parserFailSource_helper_of_frame (s := s) (t := s)
                      rfl rfl rfl hi

theorem arrayAux_step_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (f depth : Nat) (s : ParserState)
    (ih : StepIH ops A E f)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayAux ≤ f + 1) :
    HelperOutcomeSpec s (parseArrayAux ops A E (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hi : s.i ≤ s.n := by omega
  have hopen := openState_spec hshape hi hlt
  rcases hopen with ⟨hd1, hn1, hprog1, hb1, hco1, href1, hshape1⟩
  have hi1 : (openState s).i ≤ (openState s).n := by
    rw [hn1]; exact hb1
  have hpreLoop : methodPre .arrayLoop (openState s) := ⟨hshape1, hi1⟩
  have hboundLoop :
      2 * ((openState s).n - (openState s).i + 1) +
          methodFuelOffset .arrayLoop ≤ f := by
    simp only [methodFuelOffset]
    omega
  simp only [parseArrayAux]
  by_cases hempty : (openState s).i < (openState s).n ∧
      (openState s).doc[(openState s).i]? = some 0x5D
  · rw [if_pos hempty]
    have hpushBound : (openState s).i + 1 ≤ (openState s).n := by omega
    have hres := pushBuiltDom_failCall_spec_at ops A E hwell false
      (s := openState s) 1 (by decide) hpushBound
    exact HelperOutcomeSpec.of_prefix hd1 hn1 hco1 href1 hprog1 hres
  · rw [if_neg hempty]
    refine tryFailCall_step_helper (s := s) (s0 := openState s)
      hd1 hn1 hco1 href1 hprog1 hb1
      (by
        intro r hcall
        rw [← hcall]
        exact sinkBeginCall_frame_all false (openState s))
      ?_
    intro s2 hcall
    have hfr := sinkBeginCall_frame_all false (openState s)
    rw [hcall] at hfr
    rcases hfr with ⟨hd2, hn2, hi2, hco2, href2⟩
    have hshape2 : s2.n = s2.doc.size := by
      rw [hn2, hshape1, ← hd2]
    have hcur2 : s2.i ≤ s2.n := by
      rw [hi2, hn2, hn1]
      exact hb1
    have hbound2 : 2 * (s2.n - s2.i + 1) +
        methodFuelOffset .arrayLoop ≤ f := by
      rw [hn2, hi2]
      exact hboundLoop
    have hih := ih .arrayLoop depth s2 ⟨hshape2, hcur2⟩ hbound2
    have hih' : HelperOutcomeSpec s2
        (parseArrayLoop ops A E f depth s2) := by
      simpa [runParserMethod] using hih
    exact HelperOutcomeSpec.of_frame (s := openState s) (t := s2)
      hd2 hn2 hi2 hco2 href2 hih'

theorem objectAux_step_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (f depth : Nat) (s : ParserState)
    (ih : StepIH ops A E f)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .objectAux ≤ f + 1) :
    HelperOutcomeSpec s (parseObjectAux ops A E (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hi : s.i ≤ s.n := by omega
  have hopen := openState_spec hshape hi hlt
  rcases hopen with ⟨hd1, hn1, hprog1, hb1, hco1, href1, hshape1⟩
  have hi1 : (openState s).i ≤ (openState s).n := by
    rw [hn1]; exact hb1
  have hpreLoop : methodPre .objectLoop (openState s) := ⟨hshape1, hi1⟩
  have hboundLoop :
      2 * ((openState s).n - (openState s).i + 1) +
          methodFuelOffset .objectLoop ≤ f := by
    simp only [methodFuelOffset]
    omega
  simp only [parseObjectAux]
  by_cases hge : (openState s).i ≥ (openState s).n
  · rw [if_pos hge]
    have hres := parserFailSource_helper_of_frame (s := openState s)
      (t := openState s) (reason := sinkReasonUnexpectedByte)
      (offset := (openState s).i) rfl rfl rfl hi1
    exact HelperOutcomeSpec.of_prefix hd1 hn1 hco1 href1 hprog1 hres
  · rw [if_neg hge]
    have hlt1 : (openState s).i < (openState s).n := by omega
    by_cases hempty : (openState s).doc[(openState s).i]? = some 0x7D
    · rw [if_pos hempty]
      have hpushBound : (openState s).i + 1 ≤ (openState s).n := by omega
      have hres := pushBuiltDom_failCall_spec_at ops A E hwell true
        (s := openState s) 1 (by decide) hpushBound
      exact HelperOutcomeSpec.of_prefix hd1 hn1 hco1 href1 hprog1 hres
    · rw [if_neg hempty]
      by_cases hquote : (openState s).doc[(openState s).i]? = some 0x22
      · rw [if_pos hquote]
        refine tryFailCall_step_helper (s := s) (s0 := openState s)
          hd1 hn1 hco1 href1 hprog1 hb1
          (by
            intro r hcall
            rw [← hcall]
            exact sinkBeginCall_frame_all true (openState s))
          ?_
        intro s2 hcall
        have hfr := sinkBeginCall_frame_all true (openState s)
        rw [hcall] at hfr
        rcases hfr with ⟨hd2, hn2, hi2, hco2, href2⟩
        have hshape2 : s2.n = s2.doc.size := by
          rw [hn2, hshape1, ← hd2]
        have hcur2 : s2.i ≤ s2.n := by
          rw [hi2, hn2, hn1]
          exact hb1
        have hbound2 : 2 * (s2.n - s2.i + 1) +
            methodFuelOffset .objectLoop ≤ f := by
          rw [hn2, hi2]
          exact hboundLoop
        have hih := ih .objectLoop depth s2 ⟨hshape2, hcur2⟩ hbound2
        have hih' : HelperOutcomeSpec s2
            (parseObjectLoop ops A E f depth s2) := by
          simpa [runParserMethod] using hih
        exact HelperOutcomeSpec.of_frame (s := openState s) (t := s2)
          hd2 hn2 hi2 hco2 href2 hih'
      · rw [if_neg hquote]
        have hres := parserFailSource_helper_of_frame (s := openState s)
          (t := openState s) (reason := sinkReasonUnexpectedByte)
          (offset := (openState s).i) rfl rfl rfl hi1
        exact HelperOutcomeSpec.of_prefix hd1 hn1 hco1 href1 hprog1 hres

theorem HelperOutcomeSpec.match_spec {s : ParserState} {r : ScanOutcome ParserState}
    (f : ScanOutcome ParserState → ScanOutcome ParserState)
    (hr : HelperOutcomeSpec s r)
    (hok : ∀ s1, r = .ok s1 → HelperOutcomeSpec s (f (.ok s1)))
    (herr : ∀ s1 e, r = .error s1 e → HelperOutcomeSpec s (f (.error s1 e)))
    (hout : ∀ s1, r = .outOfFuel s1 → HelperOutcomeSpec s (f (.outOfFuel s1))) :
    HelperOutcomeSpec s (f r) := by
  cases hcase : r with
  | ok s1 => exact hok s1 hcase
  | error s1 e => exact herr s1 e hcase
  | outOfFuel s1 => exact hout s1 hcase

theorem loop_tail_combine {s s1 : ParserState} {step : LoopStep}
    {rec : ParserState → ScanOutcome ParserState}
    (hval : HelperOutcomeSpec s (.ok s1))
    (htail : TailSpec s1 step)
    (hrec : ∀ s2, step = .cont s2 → HelperOutcomeSpec s2 (rec s2)) :
    HelperOutcomeSpec s
      (match step with
       | .cont s2 => rec s2
       | .finish out => out) := by
  cases step with
  | finish out => exact HelperOutcomeSpec.of_ok_prefix hval htail
  | cont s2 =>
      unfold TailSpec at htail
      rcases htail with ⟨hd2, hn2, hprog2, hbound2, hco2, href2⟩
      have hval' := hval
      simp only [HelperOutcomeSpec, ScanOutcome.state] at hval'
      rcases hval' with ⟨hd1, hn1, hco1, hprog1, hbound1, href1⟩
      exact HelperOutcomeSpec.of_prefix (s := s) (s0 := s2)
        (hd2.trans hd1) (hn2.trans hn1) (hco2.trans hco1)
        (href2.trans href1) (Nat.lt_trans hprog1 hprog2) (hrec s2 rfl)

def arrayAfterValue (ops : ParserOps) (A : AllocOp) (E : Env)
    (f depth : Nat) (s : ParserState) (lead : UInt8) : ScanOutcome ParserState :=
  if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then ops.parseLiteralRun s
  else if lead = 0x2D then ops.parseNumber s
  else if 0x30 ≤ lead ∧ lead ≤ 0x39 then ops.parseNumber s
  else if lead = 0x22 then ops.parseString s false
  else if lead = 0x7B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D then
      failCallOutcome (pushBuiltDom ops A E true { s with i := s.i + 2 })
    else parseObjectAux ops A E f (depth + 1) s
  else if lead = 0x5B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D then
      failCallOutcome (pushBuiltDom ops A E false { s with i := s.i + 2 })
    else parseArrayAux ops A E f (depth + 1) s
  else returnErrorOutcome (parserFailSource s sinkReasonUnexpectedByte s.i)

theorem arrayAfterValue_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (f depth : Nat) (s : ParserState)
    (ih : StepIH ops A E f)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n) (lead : UInt8)
    (hf : 2 * (s.n - s.i + 1) ≤ f) :
    HelperOutcomeSpec s (arrayAfterValue ops A E f depth s lead) := by
  have hi : s.i ≤ s.n := by omega
  have hpreO : methodPre .objectAux s := ⟨hshape, hlt⟩
  have hpreA : methodPre .arrayAux s := ⟨hshape, hlt⟩
  unfold arrayAfterValue
  by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
  · rw [if_pos hlit]
    exact hwell.parseLiteralRun_spec s (ops.parseLiteralRun s) hi rfl
  · rw [if_neg hlit]
    by_cases hdash : lead = 0x2D
    · rw [if_pos hdash]
      exact hwell.parseNumber_spec s (ops.parseNumber s) hi rfl
    · rw [if_neg hdash]
      by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
      · rw [if_pos hdig]
        exact hwell.parseNumber_spec s (ops.parseNumber s) hi rfl
      · rw [if_neg hdig]
        by_cases hquote : lead = 0x22
        · rw [if_pos hquote]
          exact hwell.parseString_spec s false (ops.parseString s false) hi rfl
        · rw [if_neg hquote]
          by_cases hbrace : lead = 0x7B
          · rw [if_pos hbrace]
            by_cases hdepth : depth + 1 >= sinkMaxDepth
            · rw [if_pos hdepth]
              exact parserFailDepthSource_helper_of_frame (s := s) (t := s)
                rfl rfl rfl hi
            · rw [if_neg hdepth]
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
              · rw [if_pos hempty]
                apply pushBuiltDom_failCall_spec_at ops A E hwell true 2 (by decide)
                have := hempty.1
                omega
              · rw [if_neg hempty]
                have hb : 2 * (s.n - s.i + 1) +
                    methodFuelOffset .objectAux ≤ f := by
                  simp only [methodFuelOffset]
                  exact hf
                have hih := ih .objectAux (depth + 1) s hpreO hb
                simpa [runParserMethod] using hih
          · rw [if_neg hbrace]
            by_cases hbrack : lead = 0x5B
            · rw [if_pos hbrack]
              by_cases hdepth : depth + 1 >= sinkMaxDepth
              · rw [if_pos hdepth]
                exact parserFailDepthSource_helper_of_frame (s := s) (t := s)
                  rfl rfl rfl hi
              · rw [if_neg hdepth]
                by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
                · rw [if_pos hempty]
                  apply pushBuiltDom_failCall_spec_at ops A E hwell false 2 (by decide)
                  have := hempty.1
                  omega
                · rw [if_neg hempty]
                  have hb : 2 * (s.n - s.i + 1) +
                      methodFuelOffset .arrayAux ≤ f := by
                    simp only [methodFuelOffset]
                    exact hf
                  have hih := ih .arrayAux (depth + 1) s hpreA hb
                  simpa [runParserMethod] using hih
            · rw [if_neg hbrack]
              exact parserFailSource_helper_of_frame (s := s) (t := s)
                (reason := sinkReasonUnexpectedByte) (offset := s.i)
                rfl rfl rfl hi

theorem arrayLoop_step_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (f depth : Nat) (s : ParserState)
    (ih : StepIH ops A E f)
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .arrayLoop ≤ f + 1) :
    HelperOutcomeSpec s (parseArrayLoop ops A E (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hf : 2 * (s.n - s.i + 1) ≤ f := by omega
  simp only [parseArrayLoop]
  by_cases hge : s.i ≥ s.n
  · rw [if_pos hge]
    exact parserFailSource_helper_of_frame (s := s) (t := s)
      (reason := sinkReasonUnexpectedByte) (offset := s.i) rfl rfl rfl hi
  · rw [if_neg hge]
    have hlt : s.i < s.n := by omega
    cases hb : s.doc[s.i]? with
    | none =>
        dsimp only
        exact parserFailSource_helper_of_frame (s := s) (t := s)
          (reason := sinkReasonUnexpectedByte) (offset := s.i)
          rfl rfl rfl hi
    | some lead =>
        dsimp only
        change HelperOutcomeSpec s
          (match arrayAfterValue ops A E f depth s lead with
           | .ok s1 =>
               match arrayTailChoice ops s1 with
               | .cont s2 => parseArrayLoop ops A E f depth s2
               | .finish out => out
           | .error s1 e => .error s1 e
           | .outOfFuel s1 => .outOfFuel s1)
        have hafter := arrayAfterValue_spec ops A E hwell f depth s ih
          hshape hlt lead hf
        refine HelperOutcomeSpec.match_spec
          (r := arrayAfterValue ops A E f depth s lead)
          (f := fun r => match r with
            | .ok s1 =>
                match arrayTailChoice ops s1 with
                | .cont s2 => parseArrayLoop ops A E f depth s2
                | .finish out => out
            | .error s1 e => .error s1 e
            | .outOfFuel s1 => .outOfFuel s1)
          hafter ?_ ?_ ?_
        · intro s1 hcase
          change HelperOutcomeSpec s
            (match arrayTailChoice ops s1 with
             | .cont s2 => parseArrayLoop ops A E f depth s2
             | .finish out => out)
          have hval : HelperOutcomeSpec s (.ok s1) := by
            rw [hcase] at hafter
            exact hafter
          have hval' := hval
          simp only [HelperOutcomeSpec, ScanOutcome.state] at hval'
          rcases hval' with ⟨hd1, hn1, hco1, hprog1, hbound1, href1⟩
          have hshape1 : s1.n = s1.doc.size := by
            exact hn1.trans (hshape.trans (congrArg ByteArray.size hd1.symm))
          have hi1 : s1.i ≤ s1.n := by rw [hn1]; exact hbound1
          have htail := arrayTailChoice_spec ops hshape1 hi1
          cases hstep : arrayTailChoice ops s1 with
          | finish out =>
              rw [hstep] at htail
              change HelperOutcomeSpec s out
              exact HelperOutcomeSpec.of_ok_prefix hval htail
          | cont s2 =>
              rw [hstep] at htail
              change HelperOutcomeSpec s (parseArrayLoop ops A E f depth s2)
              unfold TailSpec at htail
              rcases htail with ⟨hd2, hn2, hprog2, hbound2, hco2, href2⟩
              have hshape2 : s2.n = s2.doc.size := by
                exact hn2.trans (hn1.trans (hshape.trans
                  ((congrArg ByteArray.size hd1.symm).trans
                    (congrArg ByteArray.size hd2.symm))))
              have hi2 : s2.i ≤ s2.n := by
                rw [hn2]
                exact hbound2
              have hboundRec : 2 * (s2.n - s2.i + 1) +
                  methodFuelOffset .arrayLoop ≤ f := by
                simp only [methodFuelOffset]
                omega
              have hih := ih .arrayLoop depth s2 ⟨hshape2, hi2⟩ hboundRec
              exact HelperOutcomeSpec.of_prefix
                (s := s) (s0 := s2)
                (hd2.trans hd1) (hn2.trans hn1) (hco2.trans hco1)
                (href2.trans href1) (Nat.lt_trans hprog1 hprog2)
                (by simpa [runParserMethod] using hih)
        · intro s1 e hcase
          rw [hcase] at hafter
          exact hafter
        · intro s1 hcase
          rw [hcase] at hafter
          exact hafter

theorem skipWs_from_ok_spec {s t : ParserState}
    (hd : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (href : t.refusal = s.refusal) (hprog : s.i < t.i)
    (hbound : t.i ≤ s.n) (hshape : t.n = t.doc.size) (hi : t.i ≤ t.n) :
    let w := parserSkipWs t
    w.doc = s.doc ∧ w.n = s.n ∧ s.i < w.i ∧ w.i ≤ s.n ∧
    w.cacheOn = s.cacheOn ∧ w.refusal = s.refusal ∧
    w.n = w.doc.size ∧ w.i ≤ w.n := by
  have hf := parserSkipWs_frame t
  rcases hf with ⟨hdw, hnw, -, -, -, hrefw, hcow, -⟩
  have hge := parserSkipWs_i_ge t
  have hle := parserSkipWs_i_le_n hshape hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdw.trans hd
  · exact hnw.trans hn
  · exact Nat.lt_of_lt_of_le hprog hge
  · exact hn ▸ hle
  · exact hcow.trans hco
  · exact hrefw.trans href
  · exact hnw.trans (hshape.trans (congrArg ByteArray.size hdw.symm))
  · exact hnw.symm ▸ hle

def objectAfterValue (ops : ParserOps) (A : AllocOp) (E : Env)
    (f depth : Nat) (s : ParserState) (lead : UInt8) : ScanOutcome ParserState :=
  if lead = 0x22 then ops.parseString s false
  else if lead = 0x2D then ops.parseNumber s
  else if 0x30 ≤ lead ∧ lead ≤ 0x39 then ops.parseNumber s
  else if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then ops.parseLiteral s
  else if lead = 0x7B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D then
      failCallOutcome (pushBuiltDom ops A E true { s with i := s.i + 2 })
    else parseObjectAux ops A E f (depth + 1) s
  else if lead = 0x5B then
    if depth + 1 >= sinkMaxDepth then
      returnErrorOutcome (parserFailDepthSource s s.i)
    else if s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D then
      failCallOutcome (pushBuiltDom ops A E false { s with i := s.i + 2 })
    else parseArrayAux ops A E f (depth + 1) s
  else returnErrorOutcome (parserFailSource s sinkReasonUnexpectedByte s.i)

theorem objectAfterValue_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (f depth : Nat) (s : ParserState)
    (ih : StepIH ops A E f)
    (hshape : s.n = s.doc.size) (hlt : s.i < s.n) (lead : UInt8)
    (hf : 2 * (s.n - s.i + 1) ≤ f) :
    HelperOutcomeSpec s (objectAfterValue ops A E f depth s lead) := by
  have hi : s.i ≤ s.n := by omega
  have hpreO : methodPre .objectAux s := ⟨hshape, hlt⟩
  have hpreA : methodPre .arrayAux s := ⟨hshape, hlt⟩
  unfold objectAfterValue
  by_cases hquote : lead = 0x22
  · rw [if_pos hquote]
    exact hwell.parseString_spec s false (ops.parseString s false) hi rfl
  · rw [if_neg hquote]
    by_cases hdash : lead = 0x2D
    · rw [if_pos hdash]
      exact hwell.parseNumber_spec s (ops.parseNumber s) hi rfl
    · rw [if_neg hdash]
      by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
      · rw [if_pos hdig]
        exact hwell.parseNumber_spec s (ops.parseNumber s) hi rfl
      · rw [if_neg hdig]
        by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
        · rw [if_pos hlit]
          exact hwell.parseLiteral_spec s (ops.parseLiteral s) hi rfl
        · rw [if_neg hlit]
          by_cases hbrace : lead = 0x7B
          · rw [if_pos hbrace]
            by_cases hdepth : depth + 1 >= sinkMaxDepth
            · rw [if_pos hdepth]
              exact parserFailDepthSource_helper_of_frame (s := s) (t := s)
                rfl rfl rfl hi
            · rw [if_neg hdepth]
              by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x7D
              · rw [if_pos hempty]
                apply pushBuiltDom_failCall_spec_at ops A E hwell true 2 (by decide)
                have := hempty.1
                omega
              · rw [if_neg hempty]
                have hb : 2 * (s.n - s.i + 1) +
                    methodFuelOffset .objectAux ≤ f := by
                  simp only [methodFuelOffset]
                  exact hf
                have hih := ih .objectAux (depth + 1) s hpreO hb
                simpa [runParserMethod] using hih
          · rw [if_neg hbrace]
            by_cases hbrack : lead = 0x5B
            · rw [if_pos hbrack]
              by_cases hdepth : depth + 1 >= sinkMaxDepth
              · rw [if_pos hdepth]
                exact parserFailDepthSource_helper_of_frame (s := s) (t := s)
                  rfl rfl rfl hi
              · rw [if_neg hdepth]
                by_cases hempty : s.i + 1 < s.n ∧ s.doc[s.i + 1]? = some 0x5D
                · rw [if_pos hempty]
                  apply pushBuiltDom_failCall_spec_at ops A E hwell false 2 (by decide)
                  have := hempty.1
                  omega
                · rw [if_neg hempty]
                  have hb : 2 * (s.n - s.i + 1) +
                      methodFuelOffset .arrayAux ≤ f := by
                    simp only [methodFuelOffset]
                    exact hf
                  have hih := ih .arrayAux (depth + 1) s hpreA hb
                  simpa [runParserMethod] using hih
            · rw [if_neg hbrack]
              exact parserFailSource_helper_of_frame (s := s) (t := s)
                (reason := sinkReasonUnexpectedByte) (offset := s.i)
                rfl rfl rfl hi

theorem objectLoop_step_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) (f depth : Nat) (s : ParserState)
    (ih : StepIH ops A E f)
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n)
    (hbound : 2 * (s.n - s.i + 1) + methodFuelOffset .objectLoop ≤ f + 1) :
    HelperOutcomeSpec s (parseObjectLoop ops A E (f + 1) depth s) := by
  simp only [methodFuelOffset] at hbound
  have hf : 2 * (s.n - s.i + 1) ≤ f := by omega
  simp only [parseObjectLoop]
  have hkey := parseObjectKey_spec ops A E hwell hshape hi
  cases hk : parseObjectKey ops A s with
  | error s1 e =>
      rw [hk] at hkey
      dsimp only
      exact hkey
  | outOfFuel s1 =>
      rw [hk] at hkey
      dsimp only
      exact hkey
  | ok s_key =>
      rw [hk] at hkey
      dsimp only
      have hkey' := hkey
      simp only [HelperOutcomeSpec, ScanOutcome.state] at hkey'
      rcases hkey' with ⟨hdK, hnK, hcoK, hprogK, hboundK, hrefK⟩
      have hshapeKey : s_key.n = s_key.doc.size := by
        exact hnK.trans (hshape.trans (congrArg ByteArray.size hdK.symm))
      have hiKey : s_key.i ≤ s_key.n := by rw [hnK]; exact hboundK
      have hcol := parseObjectColon_spec (s := s_key) hshapeKey hiKey
      cases hc : parseObjectColon s_key with
      | error s1 e =>
          rw [hc] at hcol
          dsimp only
          exact HelperOutcomeSpec.of_ok_prefix hkey hcol
      | outOfFuel s1 =>
          rw [hc] at hcol
          dsimp only
          exact HelperOutcomeSpec.of_ok_prefix hkey hcol
      | ok s_colon =>
          rw [hc] at hcol
          dsimp only
          have hvalColon : HelperOutcomeSpec s (.ok s_colon) :=
            HelperOutcomeSpec.of_ok_prefix hkey hcol
          have hvC := hvalColon
          simp only [HelperOutcomeSpec, ScanOutcome.state] at hvC
          rcases hvC with ⟨hdC, hnC, hcoC, hprogC, hboundC, hrefC⟩
          have hshapeC : s_colon.n = s_colon.doc.size := by
            exact hnC.trans (hshape.trans (congrArg ByteArray.size hdC.symm))
          have hiC : s_colon.i ≤ s_colon.n := by rw [hnC]; exact hboundC
          have hws := skipWs_from_ok_spec (s := s) (t := s_colon)
            hdC hnC hcoC hrefC hprogC hboundC hshapeC hiC
          rcases hws with ⟨hdW, hnW, hprogW, hboundW, hcoW, hrefW,
            hshapeW, hiW⟩
          by_cases hge : (parserSkipWs s_colon).i ≥
              (parserSkipWs s_colon).n
          · rw [if_pos hge]
            exact parserFailSource_helper_of_frame (s := s)
              (t := parserSkipWs s_colon)
              (reason := sinkReasonUnexpectedByte)
              (offset := (parserSkipWs s_colon).i)
              hdW hnW hcoW hboundW
          · rw [if_neg hge]
            have hltW : (parserSkipWs s_colon).i <
                (parserSkipWs s_colon).n := by omega
            cases hb : (parserSkipWs s_colon).doc[
                (parserSkipWs s_colon).i]? with
            | none =>
                dsimp only
                exact parserFailSource_helper_of_frame (s := s)
                  (t := parserSkipWs s_colon)
                  (reason := sinkReasonUnexpectedByte)
                  (offset := (parserSkipWs s_colon).i)
                  hdW hnW hcoW hboundW
            | some lead =>
                dsimp only
                change HelperOutcomeSpec s
                  (match objectAfterValue ops A E f depth
                      (parserSkipWs s_colon) lead with
                   | .ok s1 =>
                       match objectTailChoice ops s1 with
                       | .cont s2 => parseObjectLoop ops A E f depth s2
                       | .finish out => out
                   | .error s1 e => .error s1 e
                   | .outOfFuel s1 => .outOfFuel s1)
                refine HelperOutcomeSpec.of_prefix (s := s)
                  (s0 := parserSkipWs s_colon)
                  hdW hnW hcoW hrefW hprogW ?_
                have hfW : 2 * ((parserSkipWs s_colon).n -
                    (parserSkipWs s_colon).i + 1) ≤ f := by
                  omega
                have hafter := objectAfterValue_spec ops A E hwell f depth
                  (parserSkipWs s_colon) ih hshapeW hltW lead hfW
                refine HelperOutcomeSpec.match_spec
                  (r := objectAfterValue ops A E f depth
                    (parserSkipWs s_colon) lead)
                  (f := fun r => match r with
                    | .ok s1 =>
                        match objectTailChoice ops s1 with
                        | .cont s2 =>
                            parseObjectLoop ops A E f depth s2
                        | .finish out => out
                    | .error s1 e => .error s1 e
                    | .outOfFuel s1 => .outOfFuel s1)
                  hafter ?_ ?_ ?_
                · intro s1 hcase
                  change HelperOutcomeSpec (parserSkipWs s_colon)
                    (match objectTailChoice ops s1 with
                     | .cont s2 =>
                         parseObjectLoop ops A E f depth s2
                     | .finish out => out)
                  have hvalW : HelperOutcomeSpec (parserSkipWs s_colon)
                      (.ok s1) := by
                    rw [hcase] at hafter
                    exact hafter
                  have hvalW' := hvalW
                  simp only [HelperOutcomeSpec, ScanOutcome.state] at hvalW'
                  rcases hvalW' with ⟨hd1, hn1, hco1, hprog1, hbound1,
                    href1⟩
                  have hshape1 : s1.n = s1.doc.size := by
                    exact hn1.trans (hshapeW.trans
                      (congrArg ByteArray.size hd1.symm))
                  have hi1 : s1.i ≤ s1.n := by rw [hn1]; exact hbound1
                  have htail := objectTailChoice_spec ops hshape1 hi1
                  cases hstep : objectTailChoice ops s1 with
                  | finish out =>
                      rw [hstep] at htail
                      change HelperOutcomeSpec (parserSkipWs s_colon) out
                      exact HelperOutcomeSpec.of_ok_prefix hvalW htail
                  | cont s2 =>
                      rw [hstep] at htail
                      change HelperOutcomeSpec (parserSkipWs s_colon)
                        (parseObjectLoop ops A E f depth s2)
                      unfold TailSpec at htail
                      rcases htail with ⟨hd2, hn2, hprog2, hbound2,
                        hco2, href2⟩
                      have hshape2 : s2.n = s2.doc.size := by
                        exact hn2.trans (hn1.trans (hshapeW.trans
                          ((congrArg ByteArray.size hd1.symm).trans
                            (congrArg ByteArray.size hd2.symm))))
                      have hi2 : s2.i ≤ s2.n := by
                        rw [hn2]; exact hbound2
                      have hrecBound : 2 * (s2.n - s2.i + 1) +
                          methodFuelOffset .objectLoop ≤ f := by
                        simp only [methodFuelOffset]
                        omega
                      have hih := ih .objectLoop depth s2
                        ⟨hshape2, hi2⟩ hrecBound
                      exact HelperOutcomeSpec.of_prefix
                        (s := parserSkipWs s_colon) (s0 := s2)
                        (hd2.trans hd1) (hn2.trans hn1)
                        (hco2.trans hco1) (href2.trans href1)
                        (Nat.lt_trans hprog1 hprog2)
                        (by simpa [runParserMethod] using hih)
                · intro s1 e hcase
                  rw [hcase] at hafter
                  exact hafter
                · intro s1 hcase
                  rw [hcase] at hafter
                  exact hafter

theorem runParserMethod_spec (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) :
    ∀ (fuel : Nat) (m : ParserMethod) (depth : Nat) (s : ParserState),
      methodPre m s →
      2 * (s.n - s.i + 1) + methodFuelOffset m ≤ fuel →
      HelperOutcomeSpec s (runParserMethod m ops A E fuel depth s) := by
  intro fuel
  induction fuel with
  | zero =>
      intro m depth s hpre hbound
      rcases hpre with ⟨hshape, hcur⟩
      have hi : s.i ≤ s.n := by
        cases m with
        | valueHere => exact hcur
        | arrayAux => omega
        | arrayLoop => exact hcur
        | objectAux => omega
        | objectLoop => exact hcur
      have hpos : 0 < s.n - s.i + 1 := by omega
      exfalso
      cases m <;> simp only [methodFuelOffset] at hbound <;> omega
  | succ f ih =>
      intro m depth s hpre hbound
      rcases hpre with ⟨hshape, hcur⟩
      cases m with
      | valueHere =>
          have hi : s.i ≤ s.n := hcur
          have hres := valueHere_step_spec ops A E hwell f depth s ih
            hshape hi hbound
          simpa [runParserMethod] using hres
      | arrayAux =>
          have hlt : s.i < s.n := hcur
          have hres := arrayAux_step_spec ops A E hwell f depth s ih
            hshape hlt hbound
          simpa [runParserMethod] using hres
      | arrayLoop =>
          have hi : s.i ≤ s.n := hcur
          have hres := arrayLoop_step_spec ops A E hwell f depth s ih
            hshape hi hbound
          simpa [runParserMethod] using hres
      | objectAux =>
          have hlt : s.i < s.n := hcur
          have hres := objectAux_step_spec ops A E hwell f depth s ih
            hshape hlt hbound
          simpa [runParserMethod] using hres
      | objectLoop =>
          have hi : s.i ≤ s.n := hcur
          have hres := objectLoop_step_spec ops A E hwell f depth s ih
            hshape hi hbound
          simpa [runParserMethod] using hres

theorem parseValueHere_source_contract (ops : ParserOps) (A : AllocOp)
    (E : Env) (hwell : ParserOpsWellBehaved ops) (depth : Nat)
    {s : ParserState} (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    HelperOutcomeSpec s (parseValueHereSource ops A E depth s) := by
  have hpre : methodPre .valueHere s := ⟨hshape, hi⟩
  have hbound : 2 * (s.n - s.i + 1) +
      methodFuelOffset .valueHere ≤ 2 * (s.n - s.i + 1) + 1 := by
    simp [methodFuelOffset]
  have hres := runParserMethod_spec ops A E hwell
    (2 * (s.n - s.i + 1) + 1) .valueHere depth s hpre hbound
  simpa [parseValueHereSource, runParserMethod] using hres

theorem parseArray_source_contract (ops : ParserOps) (A : AllocOp)
    (E : Env) (hwell : ParserOpsWellBehaved ops) (depth : Nat)
    {s : ParserState} (hshape : s.n = s.doc.size) (hlt : s.i < s.n) :
    HelperOutcomeSpec s (parseArraySource ops A E depth s) := by
  have hpre : methodPre .arrayAux s := ⟨hshape, hlt⟩
  have hbound : 2 * (s.n - s.i + 1) +
      methodFuelOffset .arrayAux ≤ 2 * (s.n - s.i + 1) := by
    simp [methodFuelOffset]
  have hres := runParserMethod_spec ops A E hwell
    (2 * (s.n - s.i + 1)) .arrayAux depth s hpre hbound
  simpa [parseArraySource, runParserMethod] using hres

theorem parseObject_source_contract (ops : ParserOps) (A : AllocOp)
    (E : Env) (hwell : ParserOpsWellBehaved ops) (depth : Nat)
    {s : ParserState} (hshape : s.n = s.doc.size) (hlt : s.i < s.n) :
    HelperOutcomeSpec s (parseObjectSource ops A E depth s) := by
  have hpre : methodPre .objectAux s := ⟨hshape, hlt⟩
  have hbound : 2 * (s.n - s.i + 1) +
      methodFuelOffset .objectAux ≤ 2 * (s.n - s.i + 1) := by
    simp [methodFuelOffset]
  have hres := runParserMethod_spec ops A E hwell
    (2 * (s.n - s.i + 1)) .objectAux depth s hpre hbound
  simpa [parseObjectSource, runParserMethod] using hres

def RunOutcomeSpec (s : ParserState) (r : ScanOutcome ParserState) : Prop :=
  r.state.doc = s.doc ∧ r.state.n = s.n ∧
  r.state.cacheOn = parserCacheUsable s ∧
  match r with
  | .ok s' => s.i < s'.i ∧ s'.i ≤ s.n ∧ s'.refusal = s.refusal
  | .error s' _ => s'.i ≤ s.n
  | .outOfFuel _ => False

theorem run_parseValue_helper {s s3 : ParserState} {r : ScanOutcome ParserState}
    (hd : s3.doc = s.doc) (hn : s3.n = s.n) (hle : s.i ≤ s3.i)
    (hco : s3.cacheOn = parserCacheUsable s) (href : s3.refusal = s.refusal)
    (h : HelperOutcomeSpec s3 r) : RunOutcomeSpec s r := by
  cases r with
  | ok s' =>
      simp only [HelperOutcomeSpec, ScanOutcome.state] at h
      rcases h with ⟨hdoc, hn', hco', hprog, hbound, href'⟩
      refine ⟨hdoc.trans hd, hn'.trans hn, hco'.trans hco, ?_⟩
      refine ⟨Nat.lt_of_le_of_lt hle hprog, hn ▸ hbound, ?_⟩
      exact href'.trans href
  | error s' e =>
      simp only [HelperOutcomeSpec, ScanOutcome.state] at h
      rcases h with ⟨hdoc, hn', hco', hb⟩
      exact ⟨hdoc.trans hd, hn'.trans hn, hco'.trans hco, hn ▸ hb⟩
  | outOfFuel s' =>
      simp only [HelperOutcomeSpec, ScanOutcome.state] at h
      rcases h with ⟨hdoc, hn', hco', hfalse⟩
      exact ⟨hdoc.trans hd, hn'.trans hn, hco'.trans hco, hfalse⟩

def parserRunInit (s : ParserState) : ParserState :=
  let s1 : ParserState := { s with cacheOn := parserCacheUsable s }
  let s2 : ParserState :=
    { s1 with keyCache := keyCacheBegin s1.keyCache s1.n }
  parserSkipWs s2

theorem parserRunPre_spec {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    (parserRunInit s).doc = s.doc ∧ (parserRunInit s).n = s.n ∧
    s.i ≤ (parserRunInit s).i ∧ (parserRunInit s).i ≤ s.n ∧
    (parserRunInit s).cacheOn = parserCacheUsable s ∧
    (parserRunInit s).refusal = s.refusal ∧
    (parserRunInit s).n = (parserRunInit s).doc.size := by
  let s1 : ParserState := { s with cacheOn := parserCacheUsable s }
  let s2 : ParserState :=
    { s1 with keyCache := keyCacheBegin s1.keyCache s1.n }
  unfold parserRunInit
  change (parserSkipWs s2).doc = s.doc ∧ (parserSkipWs s2).n = s.n ∧
    s.i ≤ (parserSkipWs s2).i ∧ (parserSkipWs s2).i ≤ s.n ∧
    (parserSkipWs s2).cacheOn = parserCacheUsable s ∧
    (parserSkipWs s2).refusal = s.refusal ∧
    (parserSkipWs s2).n = (parserSkipWs s2).doc.size
  have hf := parserSkipWs_frame s2
  rcases hf with ⟨hd, hn, -, -, -, href, hco, -⟩
  have hshape2 : s2.n = s2.doc.size := by
    change s.n = s.doc.size
    exact hshape
  have hi2 : s2.i ≤ s2.n := by
    change s.i ≤ s.n
    exact hi
  have hle := parserSkipWs_i_le_n hshape2 hi2
  have hge := parserSkipWs_i_ge s2
  refine ⟨hd, hn, ?_, ?_, ?_, ?_, ?_⟩
  · change s.i ≤ (parserSkipWs s2).i
    exact hge
  · change (parserSkipWs s2).i ≤ s.n
    have h := hle
    change (parserSkipWs s2).i ≤ s.n at h
    exact h
  · change (parserSkipWs s2).cacheOn = parserCacheUsable s
    rw [hco]
  · change (parserSkipWs s2).refusal = s.refusal
    rw [href]
  · exact hn.trans (hshape.trans
      (congrArg ByteArray.size hd.symm))

theorem parserRun_source_contract (ops : ParserOps) (A : AllocOp) (E : Env)
    (hwell : ParserOpsWellBehaved ops) {s : ParserState}
    (hshape : s.n = s.doc.size) (hi : s.i ≤ s.n) :
    RunOutcomeSpec s (parserRunSource ops A E s) := by
  have hpre := parserRunPre_spec (s := s) hshape hi
  rcases hpre with ⟨hd3, hn3, hle3, hbound3, hco3, href3, hshape3⟩
  have hi3 : (parserRunInit s).i ≤ (parserRunInit s).n := by
    rw [hn3]; exact hbound3
  have hval := parseValueHere_source_contract ops A E hwell 0 hshape3 hi3
  change RunOutcomeSpec s
    (let s3 := parserRunInit s
     match parseValueHereSource ops A E 0 s3 with
     | .error s4 e => .error s4 e
     | .outOfFuel s4 => .outOfFuel s4
     | .ok s4 =>
         let s5 := parserSkipWs s4
         if s5.i < s5.n then
           returnErrorOutcome
             (parserFailSource s5 sinkReasonTrailingData s5.i)
         else .ok s5)
  dsimp only
  cases hstep : parseValueHereSource ops A E 0 (parserRunInit s) with
  | error s4 e =>
      dsimp only
      rw [hstep] at hval
      exact run_parseValue_helper hd3 hn3 hle3 hco3 href3 hval
  | outOfFuel s4 =>
      dsimp only
      rw [hstep] at hval
      exact run_parseValue_helper hd3 hn3 hle3 hco3 href3 hval
  | ok s4 =>
      dsimp only
      rw [hstep] at hval
      have hv := hval
      simp only [HelperOutcomeSpec, ScanOutcome.state] at hv
      rcases hv with ⟨hd4, hn4, hco4, hprog4, hbound4, href4⟩
      have hshape4 : s4.n = s4.doc.size := by
        exact hn4.trans (hshape3.trans (congrArg ByteArray.size hd4.symm))
      have hi4 : s4.i ≤ s4.n := by
        rw [hn4]; exact hbound4
      have hwframe := parserSkipWs_frame s4
      rcases hwframe with ⟨hwdoc, hwn, -, -, -, hwref, hwco, -⟩
      have hw_ge := parserSkipWs_i_ge s4
      have hw_le := parserSkipWs_i_le_n hshape4 hi4
      have hdoc : (parserSkipWs s4).doc = s.doc := hwdoc.trans (hd4.trans hd3)
      have hn : (parserSkipWs s4).n = s.n := hwn.trans (hn4.trans hn3)
      have hco : (parserSkipWs s4).cacheOn = parserCacheUsable s :=
        hwco.trans (hco4.trans hco3)
      have href : (parserSkipWs s4).refusal = s.refusal :=
        hwref.trans (href4.trans href3)
      have hprog : s.i < (parserSkipWs s4).i := by
        have h1 : s.i ≤ (parserRunInit s).i := hle3
        have h2 : (parserRunInit s).i < s4.i := hprog4
        have h3 : s4.i ≤ (parserSkipWs s4).i := hw_ge
        omega
      have hbnd : (parserSkipWs s4).i ≤ s.n := by
        have h1 : (parserSkipWs s4).i ≤ s4.n := hw_le
        have h2 : s4.n = s.n := hn4.trans hn3
        omega
      by_cases htrail : (parserSkipWs s4).i < (parserSkipWs s4).n
      · rw [if_pos htrail]
        dsimp only [returnErrorOutcome, parserFailSource, RunOutcomeSpec]
        refine ⟨hdoc, hn, hco, ?_⟩
        change (parserSkipWs s4).i ≤ s.n
        exact hbnd
      · rw [if_neg htrail]
        refine ⟨hdoc, hn, hco, ?_⟩
        exact ⟨hprog, hbnd, href⟩

end Zjson.ParserProof.FusedRefinement
