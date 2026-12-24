/-
Symbolic source depth-refusal core: the induction and per-step lemmas are
stated over an arbitrary base parser state and byte document, so no concrete
`nestedDoc 1025` state is reduced during elaboration.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserC18RunTraceBase

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

private theorem c18_replicate_succ_append {α : Type} (a : α) (n : Nat) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a :: List.replicate (n + 1) a = a :: (List.replicate n a ++ [a])
    rw [ih]

def c18DepthState (base : ParserState) (d : Nat) : ParserState :=
  { base with
    i := d
    snk := { base.snk with
      base := { base.snk.base with
        frames := List.replicate d c18ArrayFrame } } }

theorem c18DepthState_zero_eq {base : ParserState}
    (hi : base.i = 0) (hfr : base.snk.base.frames = []) :
    c18DepthState base 0 = base := by
  cases base with
  | mk doc n i snk mem sawHigh refusal cacheOn keyCache =>
      have hi' : i = 0 := by simpa using hi
      have hfr' : snk.base.frames = [] := by simpa using hfr
      cases snk with
      | mk sbase sp cp ce =>
          cases sbase with
          | mk refs stackCap onHeap frames pending scratch keyCache cacheEnabled =>
              simp_all [c18DepthState]

def c18DepthErr (base : ParserState) : ParserState :=
  { c18DepthState base 1024 with
    refusal :=
      { reason := sinkReasonDepthExceeded, offset := 1024, depth := true } }

/-- Symbolic source array-entry refusal at the depth boundary, for any base
state whose document is a 1026-open prefix of `[`  bytes. -/
theorem c18DepthAuxRefuse (base : ParserState)
    (hbyte : ∀ i, i < 1026 -> base.doc[i]? = some 0x5B)
    (hn : base.n = 2052) (hsize : base.doc.size = 2052)
    (hstack : base.snk.base.refs.stack = [])
    (hbase0 : c18DepthState base 0 = base) :
    let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
      m1Alloc_admissible
      (by decide : dictEnv.layout.sequence.Assumptions)
      (by decide : dictEnv.layout.unicode.Assumptions)
    parseArrayAuxInv H 4106 0 base =
      .error (c18DepthErr base) .refused := by
  dsimp only
  let H := sourceFullInvOps sampleSingletons m1Alloc dictEnv
    m1Alloc_admissible
    (by decide : dictEnv.layout.sequence.Assumptions)
    (by decide : dictEnv.layout.unicode.Assumptions)
  let errState : ParserState := c18DepthErr base
  have hNi : ∀ d, (c18DepthState base d).i = d := by intro d; rfl
  have hNdoc : ∀ d, (c18DepthState base d).doc = base.doc := by
    intro d; rfl
  have hNn : ∀ d, (c18DepthState base d).n = base.n := by
    intro d; rfl
  have hNframes : ∀ d,
      (c18DepthState base d).snk.base.frames =
        List.replicate d c18ArrayFrame := by intro d; rfl
  have hNstack : ∀ d, (c18DepthState base d).snk.base.refs.stack = [] := by
    intro d
    dsimp [c18DepthState]
    exact hstack
  have hbyteOpen : ∀ d i, i < 1026 ->
      (c18DepthState base d).doc[i]? = some 0x5B := by
    intro d i hi
    rw [hNdoc d]
    exact hbyte i hi
  have hopen_d : ∀ d, d ≤ 1023 ->
      openState (c18DepthState base d) =
        { c18DepthState base d with i := d + 1 } := by
    intro d hd
    unfold openState
    rw [show ({ c18DepthState base d with
          i := (c18DepthState base d).i + 1 } : ParserState) =
        { c18DepthState base d with i := d + 1 } by rw [hNi d]]
    apply parserSkipWs_eq_of_nonws_state
      (s := { c18DepthState base d with i := d + 1 })
    · rw [show ({ c18DepthState base d with i := d + 1 } : ParserState).i =
          d + 1 from rfl,
        show ({ c18DepthState base d with i := d + 1 } : ParserState).n =
          base.n from rfl, hn]
      omega
    · rw [show ({ c18DepthState base d with i := d + 1 } : ParserState).n =
          base.n from rfl, show
          ({ c18DepthState base d with i := d + 1 } : ParserState).doc.size =
            base.doc.size from rfl, hn, hsize]
    · have hbyte' : ({ c18DepthState base d with i := d + 1 } :
          ParserState).doc[d + 1]? = some 0x5B := by
        have hdocEq : ({ c18DepthState base d with i := d + 1 } :
            ParserState).doc = base.doc := rfl
        rw [hdocEq]
        exact hbyte (d + 1) (by omega)
      rw [hbyte']
      decide
  have hnotempty_d : ∀ d, d ≤ 1023 ->
      ¬ (({ c18DepthState base d with i := d + 1 } : ParserState).i <
          ({ c18DepthState base d with i := d + 1 } : ParserState).n ∧
        ({ c18DepthState base d with i := d + 1 } : ParserState).doc[
          ({ c18DepthState base d with i := d + 1 } : ParserState).i]? =
            some 0x5D) := by
    intro d hd h
    have hb : ({ c18DepthState base d with i := d + 1 } : ParserState).doc[
        ({ c18DepthState base d with i := d + 1 } : ParserState).i]? =
          some 0x5B := by
      simpa [hNi] using hbyteOpen d (d + 1) (by omega)
    have hsome : some (0x5B : UInt8) = some 0x5D := by
      rw [← hb]; exact h.2
    exact absurd hsome (by decide)
  have hbegin_d : ∀ d, d ≤ 1023 ->
      sinkBeginCall false ({ c18DepthState base d with i := d + 1 }) =
        (c18DepthState base (d + 1), .ok ()) := by
    intro d hd
    unfold sinkBeginCall FusedBeginDenotes
    dsimp only
    have hlen : ({ c18DepthState base d with i := d + 1 } :
        ParserState).snk.base.frames.length ≠ maxFrames := by
      rw [hNframes d]
      simp [maxFrames]
      omega
    rw [if_neg hlen]
    dsimp only
    have hstack0 : ({ c18DepthState base d with i := d + 1 } :
        ParserState).snk.base.refs.stack.length = 0 := by
      rw [hNstack d]
      rfl
    have hframesAppend :
        ({ c18DepthState base d with i := d + 1 } :
            ParserState).snk.base.frames ++
          [{ isObject := false,
             start := ({ c18DepthState base d with i := d + 1 } :
               ParserState).snk.base.refs.stack.length,
             failed := false }] =
        List.replicate (d + 1) c18ArrayFrame := by
      rw [hNframes d, hstack0]
      simpa [c18ArrayFrame] using
        (c18_replicate_succ_append c18ArrayFrame d).symm
    rw [hframesAppend]
    simp [c18DepthState]
  have hafter_open : ∀ d f, d ≤ 1022 ->
      arrayAfterValueInv H f d (c18DepthState base (d + 1)) 0x5B =
        parseArrayAuxInv H f (d + 1) (c18DepthState base (d + 1)) := by
    intro d f hd
    unfold arrayAfterValueInv
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x74 ∨
      (0x5B : UInt8) = 0x66 ∨ (0x5B : UInt8) = 0x6E))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x2D))]
    rw [if_neg (by decide : ¬ ((0x30 : UInt8) ≤ 0x5B ∧
      (0x5B : UInt8) ≤ 0x39))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x22))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
    rw [if_pos rfl]
    rw [if_neg (by unfold sinkMaxDepth; omega)]
    have hcond : ¬ ((c18DepthState base (d + 1)).i + 1 <
          (c18DepthState base (d + 1)).n ∧
        (c18DepthState base (d + 1)).doc[
          (c18DepthState base (d + 1)).i + 1]? = some 0x5D) := by
      intro h
      rw [hNi] at h
      have hb : (c18DepthState base (d + 1)).doc[d + 1 + 1]? =
          some 0x5B := hbyteOpen (d + 1) (d + 2) (by omega)
      have hsome : some (0x5B : UInt8) = some 0x5D := by
        rw [← hb]; exact h.2
      exact absurd hsome (by decide)
    rw [if_neg hcond]
  have hafter_base : ∀ f,
      arrayAfterValueInv H f 1023 (c18DepthState base 1024) 0x5B =
        .error errState .refused := by
    intro f
    unfold arrayAfterValueInv
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x74 ∨
      (0x5B : UInt8) = 0x66 ∨ (0x5B : UInt8) = 0x6E))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x2D))]
    rw [if_neg (by decide : ¬ ((0x30 : UInt8) ≤ 0x5B ∧
      (0x5B : UInt8) ≤ 0x39))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x22))]
    rw [if_neg (by decide : ¬ ((0x5B : UInt8) = 0x7B))]
    rw [if_pos rfl]
    rw [if_pos (by decide : (1023 : Nat) + 1 ≥ sinkMaxDepth)]
    unfold returnErrorOutcome parserFailDepthSource
    rw [hNi 1024]
    change ScanOutcome.error
      { c18DepthState base 1024 with
        refusal :=
          { reason := sinkReasonDepthExceeded, offset := 1024,
            depth := true } }
      .refused = ScanOutcome.error errState .refused
    rfl
  have haux : ∀ k ≤ 1023, ∀ d, d = 1023 - k ->
      parseArrayAuxInv H (4106 - 2 * d) d (c18DepthState base d) =
        .error errState .refused := by
    intro k
    induction k with
    | zero =>
      intro hk d hd
      have hd0 : d = 1023 := by omega
      subst d
      have hfuel : 4106 - 2 * 1023 = (4105 - 2 * 1023) + 1 := by omega
      rw [hfuel]
      have hstepAux := parseArrayAuxInv_step (H := H) (f := 4105 - 2 * 1023)
        (depth := 1023) (s := c18DepthState base 1023)
        (s1 := { c18DepthState base 1023 with i := 1023 + 1 })
        (s2 := c18DepthState base 1024) (hopen_d 1023 (by omega))
        (hnotempty_d 1023 (by omega)) (hbegin_d 1023 (by omega))
      rw [hstepAux]
      have hfuelL : 4105 - 2 * 1023 = (4104 - 2 * 1023) + 1 := by omega
      rw [hfuelL]
      have hlead : (c18DepthState base 1024).doc[
          (c18DepthState base 1024).i]? = some 0x5B := by
        simpa [hNi] using hbyteOpen 1024 1024 (by decide)
      rw [parseArrayLoopInv_step (H := H) (f := 4104 - 2 * 1023)
        (depth := 1023) (s := c18DepthState base 1024) (lead := 0x5B)
        (by rw [hNi, hNn]; omega) hlead]
      rw [hafter_base (4104 - 2 * 1023)]
    | succ k ih =>
      intro hk d hd
      have hd_le : d ≤ 1022 := by omega
      have hrel : d + 1 = 1023 - k := by omega
      have ih' := ih (by omega) (d + 1) hrel
      have hfuel : 4106 - 2 * d = (4105 - 2 * d) + 1 := by omega
      rw [hfuel]
      have hstepAux := parseArrayAuxInv_step (H := H) (f := 4105 - 2 * d)
        (depth := d) (s := c18DepthState base d)
        (s1 := { c18DepthState base d with i := d + 1 })
        (s2 := c18DepthState base (d + 1)) (hopen_d d (by omega))
        (hnotempty_d d (by omega)) (hbegin_d d (by omega))
      rw [hstepAux]
      have hfuelL : 4105 - 2 * d = (4104 - 2 * d) + 1 := by omega
      rw [hfuelL]
      have hlead : (c18DepthState base (d + 1)).doc[
          (c18DepthState base (d + 1)).i]? = some 0x5B := by
        simpa [hNi] using hbyteOpen (d + 1) (d + 1) (by omega)
      rw [parseArrayLoopInv_step (H := H) (f := 4104 - 2 * d)
        (depth := d) (s := c18DepthState base (d + 1)) (lead := 0x5B)
        (by rw [hNi, hNn]; omega) hlead]
      rw [hafter_open d (4104 - 2 * d) hd_le]
      have hfuelRec : 4104 - 2 * d = 4106 - 2 * (d + 1) := by omega
      rw [hfuelRec, ih']
  rw [← hbase0]
  exact haux 1023 (by decide) 0 (by decide)

end Zjson.ParserProof.FusedRefinement
