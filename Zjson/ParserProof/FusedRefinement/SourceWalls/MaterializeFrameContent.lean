/-
Protected-cell content preservation for the concrete source parser models and
the composed parser induction over `sourceFullInvOps`.

`MaterializeFrameLemmas` supplies the protected-cell liveness/disjointness
predicates, the low-level `Fused*`/deinit cell-content helpers, and the
string-effect protected/cell-content interfaces.  This module pairs those
frames with cell-content equality and proves the source string/number/literal
models and the composed parser run preserve the cell at a protected
allocation id.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.MaterializeFrameLemmas

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Classical
open Zjson.Core (AllocId PtrDesc)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Paired frame and cell-content predicates -/

/-- A parser state that keeps the protected-cell frame and the content of cell
`id` from the initial memory `m0`. -/
structure M1CellFrame (id : AllocId) (m0 : Mem) (s : ParserState) : Prop where
  frame : M1ParserFrame id s
  cell : s.mem.cells id = m0.cells id

/-- A domain state that keeps the protected-cell frame and the content of cell
`id` from the initial memory `m0`. -/
structure M1DomCellFrame (id : AllocId) (m0 : Mem) (m : Mem)
    (st : FusedDomState) : Prop where
  frame : M1Frame id m st
  cell : m.cells id = m0.cells id

theorem M1CellFrame.of_state {id : AllocId} {m0 : Mem} {s s' : ParserState}
    (h : M1CellFrame id m0 s)
    (hmem : s'.mem = s.mem)
    (hsp : s'.snk.stackPtr = s.snk.stackPtr)
    (hcp : s'.snk.cachePtr = s.snk.cachePtr)
    (hscr : s'.snk.base.scratch = s.snk.base.scratch) :
    M1CellFrame id m0 s' :=
  ⟨M1ParserFrame.of_state h.frame hmem hsp hcp hscr,
   by rw [hmem]; exact h.cell⟩

theorem M1CellFrame.to_dom {id : AllocId} {m0 : Mem} {s : ParserState}
    (h : M1CellFrame id m0 s) :
    M1DomCellFrame id m0 s.mem s.snk :=
  ⟨h.frame.to_frame, h.cell⟩

theorem M1DomCellFrame.of_ptrs {id : AllocId} {m0 : Mem} {m : Mem}
    {st st' : FusedDomState} (h : M1DomCellFrame id m0 m st)
    (hsp : st'.stackPtr = st.stackPtr)
    (hcp : st'.cachePtr = st.cachePtr)
    (hscr : st'.base.scratch = st.base.scratch) :
    M1DomCellFrame id m0 m st' :=
  ⟨h.frame.of_ptrs hsp hcp hscr, h.cell⟩

abbrev FastEscapedCellFrame (id : AllocId) (m0 : Mem)
    (r : FastEscapedResult) : Prop :=
  match r with
  | .accepted s => M1CellFrame id m0 s
  | .declined s => M1CellFrame id m0 s
  | .failed s _ => M1CellFrame id m0 s

abbrev ParserStringScanCellFrame (id : AllocId) (m0 : Mem)
    (r : ParserStringScan) : Prop :=
  match r with
  | .done s _ _ _ => M1CellFrame id m0 s
  | .accepted s => M1CellFrame id m0 s
  | .error s _ => M1CellFrame id m0 s

abbrev ScanOutcomeCellFrame (id : AllocId) (m0 : Mem)
    (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok s => M1CellFrame id m0 s
  | .error s _ => M1CellFrame id m0 s
  | .outOfFuel s => M1CellFrame id m0 s

abbrev EndResultCellFrame (id : AllocId) (m0 : Mem)
    (out : FusedEndResult) : Prop :=
  match out with
  | .ok st' m' => M1DomCellFrame id m0 m' st'
  | .error _ st' m' => M1DomCellFrame id m0 m' st'

abbrev ParseMethodCellFrame (id : AllocId) (m0 : Mem)
    (r : ParseMethodOutcome) : Prop :=
  match r with
  | .ok _ st m _ => M1DomCellFrame id m0 m st
  | .refused _ st m _ => M1DomCellFrame id m0 m st
  | .noMemory _ st m _ => M1DomCellFrame id m0 m st
  | .outOfFuel _ st m _ => M1DomCellFrame id m0 m st

abbrev LoopStepCellFrame (id : AllocId) (m0 : Mem) (step : LoopStep) : Prop :=
  match step with
  | .finish out => ScanOutcomeCellFrame id m0 out
  | .cont s => M1CellFrame id m0 s

private theorem scanOutcomeCellFrame_cells {id : AllocId} {m0 : Mem}
    {r : ScanOutcome ParserState} (h : ScanOutcomeCellFrame id m0 r) :
    ScanOutcomeCellContent id m0 r := by
  cases r with
  | ok s => exact h.cell
  | error s e => exact h.cell
  | outOfFuel s => exact h.cell

/-! ## String source model content preservation -/

private theorem string_newAscii_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    (hframe : M1CellFrame id m0 s)
    (h : effects.newAscii s bytes = .ok (s', o)) :
    M1CellFrame id m0 s' :=
  ⟨hprot.newAscii_ok hframe.frame h,
   (hcellEff.newAscii_ok hframe.frame h).trans hframe.cell⟩

private theorem string_newUnicodeKnown_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8}
    {nchars maxchar : Nat}
    (hframe : M1CellFrame id m0 s)
    (h : effects.newUnicodeKnown s bytes nchars maxchar = .ok (s', o)) :
    M1CellFrame id m0 s' :=
  ⟨hprot.newUnicodeKnown_ok hframe.frame h,
   (hcellEff.newUnicodeKnown_ok hframe.frame h).trans hframe.cell⟩

private theorem string_newUnicodeFromCodes_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s s' : ParserState} {o : ObjId} {codes : List Nat}
    {nchars maxchar : Nat}
    (hframe : M1CellFrame id m0 s)
    (h : effects.newUnicodeFromCodes s codes nchars maxchar = .ok (s', o)) :
    M1CellFrame id m0 s' :=
  ⟨hprot.newUnicodeFromCodes_ok hframe.frame h,
   (hcellEff.newUnicodeFromCodes_ok hframe.frame h).trans hframe.cell⟩

private theorem string_pushBuilt_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit}
    (hframe : M1CellFrame id m0 s)
    (h : effects.pushBuilt s built = (s', r)) :
    M1CellFrame id m0 s' :=
  ⟨hprot.pushBuilt hframe.frame h,
   (hcellEff.pushBuilt hframe.frame h).trans hframe.cell⟩

private theorem string_pushCached_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s s' : ParserState} {obj : ObjId} {r : Except Fail Unit}
    (hframe : M1CellFrame id m0 s)
    (h : effects.pushCached s obj = (s', r)) :
    M1CellFrame id m0 s' :=
  ⟨hprot.pushCached hframe.frame h,
   (hcellEff.pushCached hframe.frame h).trans hframe.cell⟩

private theorem string_rememberKey_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s : ParserState} (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (effects.rememberKey s bytes len obj) :=
  ⟨hprot.rememberKey s bytes len obj hframe.frame,
   (hcellEff.rememberKey s bytes len obj hframe.frame).trans hframe.cell⟩

private theorem string_cacheLookup_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s : ParserState} (bytes : List UInt8) (len : Nat)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (effects.cacheLookup s bytes len).2 :=
  ⟨hprot.cacheLookup s bytes len hframe.frame,
   (hcellEff.cacheLookup s bytes len hframe.frame).trans hframe.cell⟩

private theorem string_cacheStore_cellFrame {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s : ParserState} (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (effects.cacheStore s bytes len obj) :=
  ⟨hprot.cacheStore s bytes len obj hframe.frame,
   (hcellEff.cacheStore s bytes len obj hframe.frame).trans hframe.cell⟩

private theorem fastEscapedAux_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (codes : List Nat) (rawHigh : Bool),
      M1CellFrame id m0 s →
      FastEscapedCellFrame id m0
        (fastEscapedAux effects q fuel s i o maxchar codes rawHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar codes rawHigh hframe
      simp only [fastEscapedAux]
      exact hframe
  | succ fuel ih =>
      intro s i o maxchar codes rawHigh hframe
      simp only [fastEscapedAux]
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge]
        exact hframe
      · simp only [if_neg hge]
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc]
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc]
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb]
                      exact string_pushBuilt_cellFrame hprot hcellEff hframe hpb
                  | ok u =>
                      cases u
                      simp only [hpb]
                      exact M1CellFrame.of_state
                        (string_pushBuilt_cellFrame hprot hcellEff hframe hpb)
                        rfl rfl rfl rfl
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc]
              have h1 :=
                string_newUnicodeFromCodes_cellFrame hprot hcellEff hframe hnc
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      simp only [hpb]
                      exact string_pushBuilt_cellFrame hprot hcellEff h1 hpb
                  | ok u =>
                      cases u
                      simp only [hpb]
                      exact M1CellFrame.of_state
                        (string_pushBuilt_cellFrame hprot hcellEff h1 hpb)
                        rfl rfl rfl rfl
        · simp only [if_neg hc]
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl]
            exact hframe
          · simp only [if_neg hctrl]
            by_cases hne : parserDocByte s i ≠ 0x5C
            · simp only [if_pos hne]
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii]
                by_cases ho : o ≥ 64
                · simp only [if_pos ho]
                  exact hframe
                · simp only [if_neg ho]
                  exact ih s (i + 1) (o + 1) maxchar
                    (codes ++ [(parserDocByte s i).toNat]) rawHigh hframe
              · simp only [if_neg hascii]
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu]
                    exact hframe
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact hframe
                    · simp only [if_neg hnc]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        exact hframe
                      · simp only [if_neg ho]
                        exact ih s (i + k) (o + 1) (Nat.max maxchar cp)
                          (codes ++ [cp]) true hframe
            · simp only [if_neg hne]
              try dsimp only
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1]
                exact hframe
              · simp only [if_neg hi1]
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue]
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4]
                    exact hframe
                  · simp only [if_neg h4]
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx]
                        exact hframe
                    | some hi =>
                        simp only [hhx]
                        try dsimp only
                        change FastEscapedCellFrame id m0
                          (match
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                           | none => .declined s
                           | some (cp, next) =>
                               if IsNoncharacter cp then .declined s
                               else if o ≥ 64 then .declined s
                               else
                                 fastEscapedAux effects q fuel s next (o + 1)
                                   (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                   (codes ++ [cp]) rawHigh)
                        cases hres_val :
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                        | none =>
                            simp only [hres_val]
                            exact hframe
                        | some p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hres_val]
                            by_cases hnc : IsNoncharacter cp = true
                            · simp only [if_pos hnc]
                              exact hframe
                            · simp only [if_neg hnc]
                              by_cases ho : o ≥ 64
                              · simp only [if_pos ho]
                                exact hframe
                              · simp only [if_neg ho]
                                exact ih s next (o + 1)
                                  (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                  (codes ++ [cp]) rawHigh hframe
                · simp only [if_neg hue]
                  try dsimp only
                  generalize hcp_def :
                      (if parserDocByte s (i + 1) = 0x22 then some 0x22
                       else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                       else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                       else if parserDocByte s (i + 1) = 0x62 then some 0x08
                       else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                       else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                       else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                       else if parserDocByte s (i + 1) = 0x74 then some 0x09
                       else none) = cpOpt
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val]
                      exact hframe
                  | some cp =>
                      simp only [hcp_val]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        exact hframe
                      · simp only [if_neg ho]
                        exact ih s (i + 1 + 1) (o + 1)
                          (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                          (codes ++ [cp]) rawHigh hframe

private theorem fastEscapedSource_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s : ParserState) (q : Nat) (hframe : M1CellFrame id m0 s) :
    FastEscapedCellFrame id m0 (fastEscapedSource effects s q) := by
  unfold fastEscapedSource
  exact fastEscapedAux_cell_content hprot hcellEff q (s.n + 1) s (q + 1) 0 0 []
    false hframe

private theorem parserTailScan_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      M1CellFrame id m0 s →
      ParserStringScanCellFrame id m0
        (parserTailScan effects q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hframe
      simp only [parserTailScan]
      exact M1CellFrame.of_state hframe rfl rfl rfl rfl
  | succ fuel ih =>
      intro s j special high hframe
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge]
        exact M1CellFrame.of_state hframe rfl rfl rfl rfl
      · simp only [if_neg hge]
        by_cases hq : parserDocByte s j = 0x22
        · simp only [if_pos hq]
          exact hframe
        · simp only [if_neg hq]
          by_cases hb : parserDocByte s j = 0x5C
          · simp only [if_pos hb]
            have hfs := fastEscapedSource_cell_content hprot hcellEff s q hframe
            cases hf : fastEscapedSource effects s q with
            | accepted s' =>
                simp only [hf] at hfs ⊢
                exact hfs
            | failed s' e =>
                simp only [hf] at hfs ⊢
                exact hfs
            | declined n =>
                simp only [hf] at hfs ⊢
                exact ih s (j + 2) true high hframe
          · simp only [if_neg hb]
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20))
              (high || decide (0x80 ≤ (parserDocByte s j).toNat)) hframe

private theorem parserBlockScan_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      M1CellFrame id m0 s →
      ParserStringScanCellFrame id m0
        (parserBlockScan effects q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hframe
      simp only [parserBlockScan]
      exact parserTailScan_cell_content hprot hcellEff q (s.n + 1) s i special
        hvHigh hframe
  | succ fuel ih =>
      intro s i special hvHigh hframe
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            simp only [hfs]
            exact ih s (i + 32) special hvHigh' hframe
        | some k =>
            simp only [hfs]
            by_cases hq : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hq]
              exact hframe
            · simp only [if_neg hq]
              by_cases hb : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hb]
                have hfsp := fastEscapedSource_cell_content hprot hcellEff s q hframe
                cases hf : fastEscapedSource effects s q with
                | accepted s' =>
                    simp only [hf] at hfsp ⊢
                    exact hfsp
                | failed s' e =>
                    simp only [hf] at hfsp ⊢
                    exact hfsp
                | declined n =>
                    simp only [hf] at hfsp ⊢
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close => exact hframe
                    | none =>
                        exact M1CellFrame.of_state hframe rfl rfl rfl rfl
              · simp only [if_neg hb]
                cases hclose : ModelFused.findClose s.doc q with
                | some close => exact hframe
                | none =>
                    exact M1CellFrame.of_state hframe rfl rfl rfl rfl
      · simp only [if_neg hfit]
        exact parserTailScan_cell_content hprot hcellEff q (s.n + 1) s i special
          hvHigh hframe

private theorem parserStringScanSource_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s : ParserState) (q : Nat) (hframe : M1CellFrame id m0 s) :
    ParserStringScanCellFrame id m0 (parserStringScanSource effects s q) := by
  unfold parserStringScanSource
  exact parserBlockScan_cell_content hprot hcellEff q (s.n + 1) s (q + 1) false
    false hframe

private theorem parseStringHighSource_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s : ParserState) (bodyStart close : Nat) (cacheKeys : Bool)
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parseStringHighSource effects s bodyStart close cacheKeys) := by
  unfold parseStringHighSource
  dsimp only
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      exact M1CellFrame.of_state hframe rfl rfl rfl rfl
  | some cs =>
      dsimp only
      cases hnon : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          exact M1CellFrame.of_state hframe rfl rfl rfl rfl
      | none =>
          dsimp only
          have hframe1 : M1CellFrame id m0 { s with sawHigh := true } :=
            M1CellFrame.of_state hframe rfl rfl rfl rfl
          cases hnew : effects.newUnicodeKnown { s with sawHigh := true }
              (parserBodyBytes { s with sawHigh := true } bodyStart close)
              cs.length (parserMaxCodePoint cs) with
          | error f =>
              dsimp only
              cases hpb : effects.pushBuilt { s with sawHigh := true } (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      exact string_pushBuilt_cellFrame hprot hcellEff hframe1 hpb
                  | ok u =>
                      cases u
                      dsimp only
                      exact string_pushBuilt_cellFrame hprot hcellEff hframe1 hpb
          | ok pair =>
              obtain ⟨s2, obj⟩ := pair
              have h1 :=
                string_newUnicodeKnown_cellFrame hprot hcellEff hframe1 hnew
              dsimp only
              cases hpb : effects.pushBuilt s2 (.ok obj) with
              | mk s3 res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      exact string_pushBuilt_cellFrame hprot hcellEff h1 hpb
                  | ok u =>
                      cases u
                      dsimp only
                      have h3 := string_pushBuilt_cellFrame hprot hcellEff h1 hpb
                      by_cases hck : cacheKeys = true
                      · simp only [if_pos hck]
                        by_cases hgate :
                            (decide (close - bodyStart ≤ keyCacheMaxKey) &&
                              parserCacheUsable s3) = true
                        · simp only [if_pos hgate]
                          exact string_rememberKey_cellFrame hprot hcellEff
                            (parserBodyBytes { s with sawHigh := true } bodyStart close)
                            (close - bodyStart) obj h3
                        · simp only [if_neg hgate]
                          exact h3
                      · simp only [if_neg hck]
                        exact h3

private theorem stagedFinish_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s : ParserState) (codes : List Nat) (o maxchar close : Nat)
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (stagedFinish effects s codes o maxchar close) := by
  unfold stagedFinish
  dsimp only
  cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt s (.error f) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              exact string_pushBuilt_cellFrame hprot hcellEff hframe hpb
          | ok u =>
              cases u
              dsimp only
              have hfr := string_pushBuilt_cellFrame hprot hcellEff hframe hpb
              exact M1CellFrame.of_state hfr rfl rfl rfl rfl
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      have h1 :=
        string_newUnicodeFromCodes_cellFrame hprot hcellEff hframe hnc
      dsimp only
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              exact string_pushBuilt_cellFrame hprot hcellEff h1 hpb
          | ok u =>
              cases u
              dsimp only
              have hfr := string_pushBuilt_cellFrame hprot hcellEff h1 hpb
              exact M1CellFrame.of_state hfr rfl rfl rfl rfl

private theorem stagedDecodeAux_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (q bodyStart close : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat),
      M1CellFrame id m0 s →
      ScanOutcomeCellFrame id m0
        (stagedDecodeAux effects q bodyStart close fuel s i o maxchar
          rawHigh codes) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes hframe
      simp only [stagedDecodeAux]
      exact hframe
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes hframe
      simp only [stagedDecodeAux]
      by_cases hge : i ≥ close
      · simp only [if_pos hge]
        by_cases hrh : rawHigh = true
        · simp only [if_pos hrh]
          cases hnon : ModelFused.bodyNonchar
              ({ s with sawHigh := true } : ParserState).doc
              bodyStart close with
          | some k =>
              simp only [hnon]
              exact M1CellFrame.of_state hframe rfl rfl rfl rfl
          | none =>
              simp only [hnon]
              exact stagedFinish_cell_content hprot hcellEff
                { s with sawHigh := true } codes o maxchar close
                (M1CellFrame.of_state hframe rfl rfl rfl rfl)
        · simp only [if_neg hrh]
          exact stagedFinish_cell_content hprot hcellEff s codes o maxchar close
            hframe
      · simp only [if_neg hge]
        by_cases hctrl : parserDocByte s i < 0x20
        · simp only [if_pos hctrl]
          exact M1CellFrame.of_state hframe rfl rfl rfl rfl
        · simp only [if_neg hctrl]
          by_cases hbs : parserDocByte s i ≠ 0x5C
          · simp only [if_pos hbs]
            by_cases hascii : parserDocByte s i < 0x80
            · simp only [if_pos hascii]
              exact ih s (i + 1) (o + 1)
                (Nat.max maxchar (parserDocByte s i).toNat) rawHigh
                (codes ++ [(parserDocByte s i).toNat]) hframe
            · simp only [if_neg hascii]
              cases hu : ModelFused.utf8Step s.doc i close with
              | none =>
                  simp only [hu]
                  exact M1CellFrame.of_state hframe rfl rfl rfl rfl
              | some pk =>
                  obtain ⟨cp, k⟩ := pk
                  simp only [hu]
                  exact ih s (i + k) (o + 1) (Nat.max maxchar cp) true
                    (codes ++ [cp]) hframe
          · simp only [if_neg hbs]
            try dsimp only
            by_cases hi1 : i + 1 ≥ s.n
            · simp only [if_pos hi1]
              exact M1CellFrame.of_state hframe rfl rfl rfl rfl
            · simp only [if_neg hi1]
              by_cases hue : parserDocByte s (i + 1) = 0x75
              · simp only [if_pos hue]
                cases hesc : parserStagedUnicodeEscape s q i (i + 1) with
                | error err =>
                    simp only [hesc]
                    exact M1CellFrame.of_state hframe rfl rfl rfl rfl
                | ok pc =>
                    obtain ⟨cp, next⟩ := pc
                    simp only [hesc]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact M1CellFrame.of_state hframe rfl rfl rfl rfl
                    · simp only [if_neg hnc]
                      exact ih s next (o + 1) (Nat.max maxchar cp) rawHigh
                        (codes ++ [cp]) hframe
              · simp only [if_neg hue]
                try dsimp only
                generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt
                cases hcp_val : cpOpt with
                | none =>
                    simp only [hcp_val]
                    exact M1CellFrame.of_state hframe rfl rfl rfl rfl
                | some cp =>
                    simp only [hcp_val]
                    exact ih s (i + 1 + 1) (o + 1) (Nat.max maxchar cp)
                      rawHigh (codes ++ [cp]) hframe

private theorem parseEscapedStagedSource_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hA : effects.A.Admissible)
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s : ParserState) (q bodyStart close : Nat)
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parseEscapedStagedSource effects s q bodyStart close) := by
  unfold parseEscapedStagedSource
  dsimp only
  by_cases hsmall : close - bodyStart + 1 ≤ 64
  · simp only [if_pos hsmall]
    exact stagedDecodeAux_cell_content hprot hcellEff q bodyStart close
      (s.n + 1) s bodyStart 0 0 false [] hframe
  · simp only [if_neg hsmall]
    cases hcb : codeBufSource effects.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len' scratch' mem' =>
        dsimp only
        obtain ⟨hlen, hEnsure, halign⟩ := codeBufSource_ok_cases hcb
        have hsc := scratchEnsure_preserves_frame hA hframe.frame.wf
          hframe.frame.protected.cells hframe.frame.protected.scratch hEnsure
        let s1 : ParserState :=
          { s with
              mem := mem',
              snk := { s.snk with
                base := { s.snk.base with scratch := scratch' } } }
        have hframe1 : M1CellFrame id m0 s1 := by
          have hframe1_frame : M1ParserFrame id s1 := by
            unfold M1ParserFrame M1Frame M1ProtectedCell
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [s1]
              exact hsc.1
            · dsimp only [s1]
              rw [hsc.2.2]
              exact hframe.frame.protected.cells
            · intro p hp
              dsimp only [s1] at hp
              exact hframe.frame.protected.stack p hp
            · intro p hp
              dsimp only [s1] at hp
              exact hframe.frame.protected.cache p hp
            · intro p hp
              exact hsc.2.1 p (by simpa only [s1] using hp)
          refine ⟨hframe1_frame, ?_⟩
          dsimp only [s1]
          exact hsc.2.2.trans hframe.cell
        exact stagedDecodeAux_cell_content hprot hcellEff q bodyStart close
          (s.n + 1) s1 bodyStart 0 0 false [] hframe1
    | fail mem' =>
        dsimp only
        have hm : mem' = s.mem := codeBufSource_fail_unchanged hcb
        refine M1CellFrame.of_state hframe ?_ rfl rfl rfl
        exact hm
    | alignmentFault =>
        exact hframe
    | overflow =>
        exact hframe

private theorem parseStringPlainConstruct_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parseStringPlainConstruct effects s cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainConstruct
  by_cases hhigh : high = true
  · simp only [if_pos hhigh]
    have hscan := parseStringHighSource_cell_content hprot hcellEff s bodyStart
      close cacheKeys hframe
    cases hs : parseStringHighSource effects s bodyStart close cacheKeys with
    | ok t =>
        simp only [hs] at hscan ⊢
        exact M1CellFrame.of_state hscan rfl rfl rfl rfl
    | error t e =>
        simp only [hs] at hscan ⊢
        exact hscan
    | outOfFuel t =>
        simp only [hs] at hscan ⊢
        exact hscan
  · simp only [if_neg hhigh]
    cases hna : effects.newAscii s body with
    | error f =>
        dsimp only
        cases hpb : effects.pushBuilt s (.error f) with
        | mk s2 res =>
            cases res with
            | ok u =>
                cases u
                dsimp only
                have hfr := string_pushBuilt_cellFrame hprot hcellEff hframe hpb
                exact M1CellFrame.of_state hfr rfl rfl rfl rfl
            | error f2 =>
                dsimp only
                exact string_pushBuilt_cellFrame hprot hcellEff hframe hpb
    | ok pair =>
        obtain ⟨s1, obj⟩ := pair
        have h1 := string_newAscii_cellFrame hprot hcellEff hframe hna
        dsimp only
        cases hpb : effects.pushBuilt s1 (.ok obj) with
        | mk s2 res =>
            cases res with
            | error f2 =>
                dsimp only
                exact string_pushBuilt_cellFrame hprot hcellEff h1 hpb
            | ok u =>
                cases u
                dsimp only
                have h2 := string_pushBuilt_cellFrame hprot hcellEff h1 hpb
                by_cases hck : cacheKeys = true
                · simp only [if_pos hck]
                  by_cases hcache : cacheable = true
                  · simp only [if_pos hcache]
                    by_cases hlen : len ≤ keyCacheMaxLen
                    · simp only [if_pos hlen]
                      have hfr := string_cacheStore_cellFrame hprot hcellEff
                        body len obj
                        (string_rememberKey_cellFrame hprot hcellEff body len obj h2)
                      exact M1CellFrame.of_state hfr rfl rfl rfl rfl
                    · simp only [if_neg hlen]
                      have hfr := string_rememberKey_cellFrame hprot hcellEff
                        body len obj h2
                      exact M1CellFrame.of_state hfr rfl rfl rfl rfl
                  · simp only [if_neg hcache]
                    by_cases hlen : len ≤ keyCacheMaxLen
                    · simp only [if_pos hlen]
                      have hfr := string_cacheStore_cellFrame hprot hcellEff
                        body len obj h2
                      exact M1CellFrame.of_state hfr rfl rfl rfl rfl
                    · simp only [if_neg hlen]
                      exact M1CellFrame.of_state h2 rfl rfl rfl rfl
                · simp only [if_neg hck]
                  exact M1CellFrame.of_state h2 rfl rfl rfl rfl

private theorem parseStringPlainAfterFind_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s1 : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hframe : M1CellFrame id m0 s1) :
    ScanOutcomeCellFrame id m0
      (parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainAfterFind
  dsimp only
  by_cases hgate :
      (cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true
  · simp only [if_pos hgate]
    cases hkl : effects.cacheLookup s1 body len with
    | mk opt s2 =>
        have h2 : M1CellFrame id m0 s2 := by
          have h := string_cacheLookup_cellFrame hprot hcellEff body len hframe
          rw [hkl] at h
          exact h
        try dsimp only
        cases opt with
        | none =>
            try dsimp only
            exact parseStringPlainConstruct_cell_content hprot hcellEff s2
              cacheable cacheKeys high close bodyStart len body h2
        | some key =>
            try dsimp only
            cases hpc : effects.pushCached s2 key with
            | mk s3 res =>
                try dsimp only
                cases res with
                | error f =>
                    try dsimp only
                    exact string_pushCached_cellFrame hprot hcellEff h2 hpc
                | ok u =>
                    cases u
                    try dsimp only
                    have h3 := string_pushCached_cellFrame hprot hcellEff h2 hpc
                    by_cases hcache : cacheable = true
                    · simp only [if_pos hcache]
                      have hfr := string_rememberKey_cellFrame hprot hcellEff
                        body len key h3
                      exact M1CellFrame.of_state hfr rfl rfl rfl rfl
                    · simp only [if_neg hcache]
                      exact M1CellFrame.of_state h3 rfl rfl rfl rfl
  · simp only [if_neg hgate]
    exact parseStringPlainConstruct_cell_content hprot hcellEff s1 cacheable
      cacheKeys high close bodyStart len body hframe

private theorem parseStringPlainSource_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    (s0 : ParserState) (cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hframe : M1CellFrame id m0 s0) :
    ScanOutcomeCellFrame id m0
      (parseStringPlainSource effects s0 cacheKeys high close bodyStart len
        body) := by
  unfold parseStringPlainSource
  dsimp only
  by_cases hck : cacheKeys = true
  · simp only [if_pos hck]
    by_cases husable :
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0) = true
    · rw [if_pos husable]
      cases hfk : FusedFindKeyDenotes s0.snk.base body len with
      | mk opt bstate =>
          try dsimp only
          have hscr : bstate.scratch = s0.snk.base.scratch := by
            have h := FusedFindKeyDenotes_scratch s0.snk.base body len
            rw [hfk] at h
            exact h
          generalize hs1 :
              { s0 with snk := { s0.snk with base := bstate } } = s1
          have hframe1 : M1CellFrame id m0 s1 := by
            rw [← hs1]
            have hframe1_frame : M1ParserFrame id
                { s0 with snk := { s0.snk with base := bstate } } := by
              unfold M1ParserFrame M1Frame
              refine ⟨?_, M1ProtectedCell.of_ptrs hframe.frame.protected rfl rfl ?_⟩
              · try dsimp only
                exact hframe.frame.wf
              · try dsimp only
                exact hscr
            refine ⟨hframe1_frame, ?_⟩
            try dsimp only
            exact hframe.cell
          cases opt with
          | some key =>
              try dsimp only
              cases hpc : effects.pushCached s1 key with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      try dsimp only
                      exact string_pushCached_cellFrame hprot hcellEff hframe1 hpc
                  | ok u =>
                      cases u
                      try dsimp only
                      have hfr := string_pushCached_cellFrame hprot hcellEff hframe1 hpc
                      exact M1CellFrame.of_state hfr rfl rfl rfl rfl
          | none =>
              try dsimp only
              exact parseStringPlainAfterFind_cell_content hprot hcellEff s1
                (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
                cacheKeys high close bodyStart len body hframe1
    · rw [if_neg husable]
      exact parseStringPlainAfterFind_cell_content hprot hcellEff s0
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
        cacheKeys high close bodyStart len body hframe
  · have hcond :
        ¬((if cacheKeys = true then
              decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
            else false) = true) := by
      simp [hck]
    rw [if_neg hcond]
    exact parseStringPlainAfterFind_cell_content hprot hcellEff s0
      (if cacheKeys = true then
        decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
      else false)
      cacheKeys high close bodyStart len body hframe

theorem parseStringSource_cell_content {S : Singletons}
    {effects : ParserStringEffects S} {id : AllocId} {m0 : Mem}
    (hA : effects.A.Admissible)
    (hprot : ParserStringEffectsProtected effects id)
    (hcellEff : ParserStringEffectsCellContent effects id)
    {s : ParserState} (cacheKeys : Bool) (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellContent id m0 (parseStringSource effects s cacheKeys) := by
  have hpair : ScanOutcomeCellFrame id m0
      (parseStringSource effects s cacheKeys) := by
    unfold parseStringSource
    dsimp only
    have hscan := parserStringScanSource_cell_content hprot hcellEff s s.i
      hframe
    cases hs : parserStringScanSource effects s s.i with
    | accepted s' =>
        simp only [hs] at hscan ⊢
        exact hscan
    | error s' e =>
        simp only [hs] at hscan ⊢
        exact hscan
    | done s0 close special high =>
        simp only [hs] at hscan ⊢
        by_cases hspec : ¬ special
        · rw [if_pos hspec]
          exact parseStringPlainSource_cell_content hprot hcellEff s0
            cacheKeys high close (s.i + 1) (close - (s.i + 1))
            (parserBodyBytes s0 (s.i + 1) close) hscan
        · rw [if_neg hspec]
          exact parseEscapedStagedSource_cell_content hA hprot hcellEff s0
            s.i (s.i + 1) close hscan
  exact scanOutcomeCellFrame_cells hpair

/-! ## Number source model content preservation -/

private theorem domNewCallFrame_cellFrame {s s' : ParserState} {t : Invocation}
    {id : AllocId} {m0 : Mem}
    (hcall : DomNewCallFrame s s' t)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 s' :=
  M1CellFrame.of_state hframe hcall.mem_eq hcall.stackPtr_eq hcall.cachePtr_eq
    hcall.scratch_eq

private theorem ParserNewSignedOk_cellFrame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Int} {id : AllocId} {m0 : Mem}
    (h : ParserNewSignedOk S E s s' o v)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 s' := by
  unfold ParserNewSignedOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_cellFrame hcall hframe

private theorem ParserNewUnsignedOk_cellFrame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {v : Nat} {id : AllocId} {m0 : Mem}
    (h : ParserNewUnsignedOk S E s s' o v)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 s' := by
  unfold ParserNewUnsignedOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_cellFrame hcall hframe

private theorem ParserNewFloatOk_cellFrame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bits : UInt64} {id : AllocId}
    {m0 : Mem}
    (h : ParserNewFloatOk S E s s' o bits)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 s' := by
  unfold ParserNewFloatOk at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_cellFrame hcall hframe

private theorem ParserNewBigIntOk_cellFrame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8} {id : AllocId}
    {m0 : Mem}
    (h : ParserNewBigIntOk S E s s' bytes o)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 s' := by
  unfold ParserNewBigIntOk at h
  rcases h with ⟨_, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_cellFrame hcall hframe

private theorem ParserNewFloatLexemeOk_cellFrame {S : Singletons} {E : Env}
    {s s' : ParserState} {o : ObjId} {bytes : List UInt8} {id : AllocId}
    {m0 : Mem}
    (h : ParserNewFloatLexemeOk S E s s' bytes o)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 s' := by
  unfold ParserNewFloatLexemeOk at h
  rcases h with ⟨_, _, _, _, _, _, _, hcall, _, _⟩
  exact domNewCallFrame_cellFrame hcall hframe

private theorem chooseSuccess_cellFrame {P : ParserState → ObjId → Prop}
    {s' : ParserState} {o : ObjId} {id : AllocId} {m0 : Mem}
    (hP : ∀ {s' o}, P s' o → M1CellFrame id m0 s')
    (h : (if hex : ∃ p : ParserState × ObjId, P p.1 p.2 then
            let p := Classical.choose hex
            (Except.ok (p.1, p.2) : Except Fail (ParserState × ObjId))
          else
            (Except.error Fail.pyError : Except Fail (ParserState × ObjId))) =
          .ok (s', o)) :
    M1CellFrame id m0 s' := by
  by_cases hex : ∃ p : ParserState × ObjId, P p.1 p.2
  · rw [dif_pos hex] at h
    dsimp only at h
    injection h with hpair
    injection hpair with hs ho
    have hspec := Classical.choose_spec hex
    have hspec' : P s' o := by
      rw [← hs, ← ho]
      exact hspec
    exact hP hspec'
  · rw [dif_neg hex] at h
    cases h

private theorem selectNewSigned_cellFrame {S : Singletons} {E : Env}
    {id : AllocId} {m0 : Mem} {s s' : ParserState} {o : ObjId} {v : Int}
    (hframe : M1CellFrame id m0 s)
    (h : selectNewSigned S E s v = .ok (s', o)) :
    M1CellFrame id m0 s' := by
  unfold selectNewSigned at h
  exact chooseSuccess_cellFrame
    (P := fun s' o => ParserNewSignedOk S E s s' o v)
    (fun hrel => ParserNewSignedOk_cellFrame hrel hframe) h

private theorem selectNewUnsigned_cellFrame {S : Singletons} {E : Env}
    {id : AllocId} {m0 : Mem} {s s' : ParserState} {o : ObjId} {v : Nat}
    (hframe : M1CellFrame id m0 s)
    (h : selectNewUnsigned S E s v = .ok (s', o)) :
    M1CellFrame id m0 s' := by
  unfold selectNewUnsigned at h
  exact chooseSuccess_cellFrame
    (P := fun s' o => ParserNewUnsignedOk S E s s' o v)
    (fun hrel => ParserNewUnsignedOk_cellFrame hrel hframe) h

private theorem selectNewFloat_cellFrame {S : Singletons} {E : Env}
    {id : AllocId} {m0 : Mem} {s s' : ParserState} {o : ObjId}
    {bits : UInt64}
    (hframe : M1CellFrame id m0 s)
    (h : selectNewFloat S E s bits = .ok (s', o)) :
    M1CellFrame id m0 s' := by
  unfold selectNewFloat at h
  exact chooseSuccess_cellFrame
    (P := fun s' o => ParserNewFloatOk S E s s' o bits)
    (fun hrel => ParserNewFloatOk_cellFrame hrel hframe) h

private theorem selectNewBigInt_cellFrame {S : Singletons} {E : Env}
    {id : AllocId} {m0 : Mem} {s s' : ParserState} {o : ObjId}
    {bytes : List UInt8}
    (hframe : M1CellFrame id m0 s)
    (h : selectNewBigInt S E s bytes = .ok (s', o)) :
    M1CellFrame id m0 s' := by
  unfold selectNewBigInt at h
  exact chooseSuccess_cellFrame
    (P := fun s' o => ParserNewBigIntOk S E s s' bytes o)
    (fun hrel => ParserNewBigIntOk_cellFrame hrel hframe) h

private theorem selectNewFloatLexeme_cellFrame {S : Singletons} {E : Env}
    {id : AllocId} {m0 : Mem} {s s' : ParserState} {o : ObjId}
    {bytes : List UInt8}
    (hframe : M1CellFrame id m0 s)
    (h : selectNewFloatLexeme S E s bytes = .ok (s', o)) :
    M1CellFrame id m0 s' := by
  unfold selectNewFloatLexeme at h
  exact chooseSuccess_cellFrame
    (P := fun s' o => ParserNewFloatLexemeOk S E s s' bytes o)
    (fun hrel => ParserNewFloatLexemeOk_cellFrame hrel hframe) h

private theorem sinkPushBuiltCall_cellFrame {A : AllocOp} {E : Env}
    {id : AllocId} {m0 : Mem} (hA : A.Admissible)
    {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit}
    (hframe : M1CellFrame id m0 s)
    (h : sinkPushBuiltCall A E s built = (s', r)) :
    M1CellFrame id m0 s' := by
  unfold sinkPushBuiltCall at h
  cases hden : FusedPushBuiltDenotes A E s.mem s.snk built with
  | ok st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      have hfr := FusedPushBuiltDenotes_preserves_frame_ok hA
        (hframe.frame : M1Frame id s.mem s.snk) hden
      have hce := FusedPushBuiltDenotes_preserves_cell_content
        (A := A) (E := E) (built := built) (id := id) hA
        (hframe.frame : M1Frame id s.mem s.snk)
      simp only [hden] at hce
      exact ⟨hfr, hce.trans hframe.cell⟩
  | error e st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      have hfr := FusedPushBuiltDenotes_preserves_frame_error
        (hframe.frame : M1Frame id s.mem s.snk) hden
      have hce := FusedPushBuiltDenotes_preserves_cell_content
        (A := A) (E := E) (built := built) (id := id) hA
        (hframe.frame : M1Frame id s.mem s.snk)
      simp only [hden] at hce
      exact ⟨hfr, hce.trans hframe.cell⟩

private theorem sourceNumberEffects_push_cellFrame {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} {m0 : Mem}
    (hA : A.Admissible)
    {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit}
    (hframe : M1CellFrame id m0 s)
    (h : (sourceNumberEffects S A E).pushBuilt s built = (s', r)) :
    M1CellFrame id m0 s' := by
  dsimp only [sourceNumberEffects] at h
  exact sinkPushBuiltCall_cellFrame hA hframe h

private theorem parserNumberPushBuiltOutcome_cell_content {S : Singletons}
    {effects : ParserNumberEffects S} {id : AllocId} {m0 : Mem}
    (hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1CellFrame id m0 s →
      effects.pushBuilt s built = (s', r) → M1CellFrame id m0 s')
    {s : ParserState} (hframe : M1CellFrame id m0 s)
    (built : Except Fail ObjId) :
    ScanOutcomeCellFrame id m0
      (parserNumberPushBuiltOutcome effects s built) := by
  unfold parserNumberPushBuiltOutcome
  cases hpb : effects.pushBuilt s built with
  | mk s' res =>
      have hfr := hpush hframe hpb
      cases res with
      | ok u =>
          cases u
          exact hfr
      | error err =>
          exact hfr

private theorem numberFinish_signed_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} {m0 : Mem}
    (hA : A.Admissible) {s : ParserState} {stop : Nat} {v : Int}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewSigned S E { s with i := stop } v)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1CellFrame id m0 s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1CellFrame id m0 s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_cellFrame (S := S) (A := A) (E := E)
      (id := id) (m0 := m0) hA hf h
  have hframeS : M1CellFrame id m0 { s with i := stop } :=
    M1CellFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewSigned S E { s with i := stop } v with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewSigned_cellFrame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush h2 (.ok obj)

private theorem numberFinish_unsigned_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} {m0 : Mem}
    (hA : A.Admissible) {s : ParserState} {stop : Nat} {v : Nat}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewUnsigned S E { s with i := stop } v)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1CellFrame id m0 s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1CellFrame id m0 s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_cellFrame (S := S) (A := A) (E := E)
      (id := id) (m0 := m0) hA hf h
  have hframeS : M1CellFrame id m0 { s with i := stop } :=
    M1CellFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewUnsigned S E { s with i := stop } v with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewUnsigned_cellFrame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush h2 (.ok obj)

private theorem numberFinish_float_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} {m0 : Mem}
    (hA : A.Admissible) {s : ParserState} {stop : Nat} {bits : UInt64}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewFloat S E { s with i := stop } bits)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1CellFrame id m0 s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1CellFrame id m0 s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_cellFrame (S := S) (A := A) (E := E)
      (id := id) (m0 := m0) hA hf h
  have hframeS : M1CellFrame id m0 { s with i := stop } :=
    M1CellFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewFloat S E { s with i := stop } bits with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewFloat_cellFrame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush h2 (.ok obj)

private theorem numberFinish_bigint_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} {m0 : Mem}
    (hA : A.Admissible) {s : ParserState} {stop : Nat}
    {bytes : List UInt8}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop } (selectNewBigInt S E { s with i := stop } bytes)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1CellFrame id m0 s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1CellFrame id m0 s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_cellFrame (S := S) (A := A) (E := E)
      (id := id) (m0 := m0) hA hf h
  have hframeS : M1CellFrame id m0 { s with i := stop } :=
    M1CellFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewBigInt S E { s with i := stop } bytes with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewBigInt_cellFrame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush h2 (.ok obj)

private theorem numberFinish_floatLexeme_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} {m0 : Mem}
    (hA : A.Admissible) {s : ParserState} {stop : Nat}
    {bytes : List UInt8}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parserNumberFinishConstruction (sourceNumberEffects S A E)
        { s with i := stop }
        (selectNewFloatLexeme S E { s with i := stop } bytes)) := by
  have hpush : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit}, M1CellFrame id m0 s ->
      (sourceNumberEffects S A E).pushBuilt s built = (s', r) ->
      M1CellFrame id m0 s' := by
    intro s s' built r hf h
    exact sourceNumberEffects_push_cellFrame (S := S) (A := A) (E := E)
      (id := id) (m0 := m0) hA hf h
  have hframeS : M1CellFrame id m0 { s with i := stop } :=
    M1CellFrame.of_state hframe rfl rfl rfl rfl
  cases hnew : selectNewFloatLexeme S E { s with i := stop } bytes with
  | error f =>
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush hframeS (.error f)
  | ok pair =>
      obtain ⟨s2, obj⟩ := pair
      have h2 := selectNewFloatLexeme_cellFrame hframeS hnew
      simp only [parserNumberFinishConstruction]
      exact parserNumberPushBuiltOutcome_cell_content hpush h2 (.ok obj)

theorem parseNumberSource_cell_content {S : Singletons}
    {A : AllocOp} {E : Env} {id : AllocId} {m0 : Mem} {s : ParserState}
    (hA : A.Admissible) (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellContent id m0
      (parseNumberSource (sourceNumberEffects S A E) s) := by
  have hpair : ScanOutcomeCellFrame id m0
      (parseNumberSource (sourceNumberEffects S A E) s) := by
    unfold parseNumberSource
    dsimp only
    simp only [sourceNumberEffects]
    generalize hfnr : fastNumberAtSource s.doc s.n s.i = fnr
    cases hkind : fnr.kind with
    | integer =>
        dsimp only
        simpa only [sourceNumberEffects] using
          (numberFinish_signed_cell_content (id := id) (m0 := m0)
            (stop := fnr.end) (v := fnr.ival) hA hframe)
    | floating =>
        dsimp only
        simpa only [sourceNumberEffects] using
          (numberFinish_float_cell_content (id := id) (m0 := m0)
            (stop := fnr.end) (bits := Float.toBits fnr.fval) hA hframe)
    | none =>
        dsimp only
        cases hgen : parseNumberGeneralSource s.doc s.n s.i with
        | refused reason off =>
            dsimp only
            exact M1CellFrame.of_state hframe rfl rfl rfl rfl
        | signed stop v =>
            dsimp only
            simpa only [sourceNumberEffects] using
              (numberFinish_signed_cell_content (id := id) (m0 := m0)
                (stop := stop) (v := v) hA hframe)
        | unsigned stop v =>
            dsimp only
            simpa only [sourceNumberEffects] using
              (numberFinish_unsigned_cell_content (id := id) (m0 := m0)
                (stop := stop) (v := v) hA hframe)
        | float stop f =>
            dsimp only
            simpa only [sourceNumberEffects] using
              (numberFinish_float_cell_content (id := id) (m0 := m0)
                (stop := stop) (bits := Float.toBits f) hA hframe)
        | bigint stop lex =>
            dsimp only
            simpa only [sourceNumberEffects] using
              (numberFinish_bigint_cell_content (id := id) (m0 := m0)
                (stop := stop) (bytes := lex) hA hframe)
        | floatLexeme stop lex =>
            dsimp only
            simpa only [sourceNumberEffects] using
              (numberFinish_floatLexeme_cell_content (id := id)
                (m0 := m0) (stop := stop) (bytes := lex) hA hframe)
  exact scanOutcomeCellFrame_cells hpair

/-! ## Literal source model content preservation -/

private theorem adaptParseMethodOutcome_cell_content {id : AllocId}
    {m0 : Mem} {s : ParserState} {r : ParseMethodOutcome}
    (h : ParseMethodCellFrame id m0 r) :
    ScanOutcomeCellFrame id m0 (adaptParseMethodOutcome s r) := by
  cases r with
  | ok cursor st m refusal =>
      exact ⟨M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h.frame rfl rfl, h.cell⟩
  | refused cursor st m refusal =>
      exact ⟨M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h.frame rfl rfl, h.cell⟩
  | noMemory cursor st m refusal =>
      exact ⟨M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h.frame rfl rfl, h.cell⟩
  | outOfFuel cursor st m refusal =>
      exact ⟨M1Frame.to_parser
        (s := { s with i := cursor, snk := st, mem := m, refusal := refusal })
        h.frame rfl rfl, h.cell⟩

theorem parseLiteralAdapter_cell_content {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {m0 : Mem}
    (objTrue objFalse objNull : ObjId) {s : ParserState}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parseLiteralAdapter A objTrue objFalse objNull s) := by
  unfold parseLiteralAdapter
  apply adaptParseMethodOutcome_cell_content
  unfold parseLiteralSource
  cases hlit : literalAtSource s.doc s.i objTrue objFalse objNull with
  | badLiteral off =>
      simp only [hlit]
      exact hframe.to_dom
  | ok after obj =>
      simp only [hlit]
      cases hpush : FusedPushCachedDenotes A s.mem s.snk obj with
      | ok st' m' =>
          simp only [hpush]
          have hfr := FusedPushCachedDenotes_preserves_frame_ok hA
            hframe.frame.to_frame hpush
          have hce := FusedPushCachedDenotes_preserves_cell_content
            (A := A) (obj := obj) (id := id) hA
            (hframe.frame.to_frame : M1Frame id s.mem s.snk)
          simp only [hpush] at hce
          exact ⟨hfr, hce.trans hframe.cell⟩
      | error e st' m' =>
          simp only [hpush]
          have hfr := FusedPushCachedDenotes_preserves_frame_error
            hframe.frame.to_frame hpush
          have hce := FusedPushCachedDenotes_preserves_cell_content
            (A := A) (obj := obj) (id := id) hA
            (hframe.frame.to_frame : M1Frame id s.mem s.snk)
          simp only [hpush] at hce
          exact ⟨hfr, hce.trans hframe.cell⟩

private theorem literalRunPush_cellContent {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {m0 : Mem}
    {m : Mem} {st : FusedDomState} {obj : ObjId}
    (hframe : M1DomCellFrame id m0 m st) :
    match literalRunPush A m st obj with
    | .ok st' m' => M1DomCellFrame id m0 m' st'
    | .error _ st' m' => M1DomCellFrame id m0 m' st' := by
  unfold literalRunPush
  by_cases heq : st.base.refs.stack.length = st.base.stackCap
  · rw [if_pos heq]
    cases hres : FusedReserveDenotes A m st
        (st.base.refs.stack.length + 1) with
    | fail mf =>
        have hmf : mf = m := FusedEnsureDenotes_fail_eq
          (by simpa [FusedReserveDenotes] using hres)
        simp only [hres, hmf]
        exact hframe
    | ok es me =>
        simp only [hres]
        have hEnsure : FusedEnsureDenotes A m st
            (st.base.refs.stack.length + 1) = .ok es me := by
          simpa [FusedReserveDenotes] using hres
        have heframe := FusedEnsureDenotes_preserves_frame hA hframe.frame hEnsure
        have hecell := FusedEnsureDenotes_preserves_cell_content hA hframe.frame hEnsure
        have hwrite := writeStackSlotMem_cells_other
          (retainPushStackState es obj) me es.base.refs.stack.length
          (id := id) (fun p hp => by
            rw [retainPushStackState_stackPtr] at hp
            exact (heframe.prot.stack p hp).symm)
        have hwf := writeStackSlotMem_wf (retainPushStackState es obj) me
          es.base.refs.stack.length heframe.wf
        have hprot := M1ProtectedCell.of_cell_ptrs heframe.prot hwrite
          (retainPushStackState_stackPtr es obj)
          (retainPushStackState_cachePtr es obj)
          (retainPushStackState_scratch es obj)
        exact ⟨⟨hwf, hprot⟩, hwrite.trans (hecell.trans hframe.cell)⟩
  · rw [if_neg heq]
    dsimp only
    have hwrite := writeStackSlotMem_cells_other
      (retainPushStackState st obj) m st.base.refs.stack.length
      (id := id) (fun p hp => by
        rw [retainPushStackState_stackPtr] at hp
        exact (hframe.frame.prot.stack p hp).symm)
    have hwf := writeStackSlotMem_wf (retainPushStackState st obj) m
      st.base.refs.stack.length hframe.frame.wf
    have hprot := M1ProtectedCell.of_cell_ptrs hframe.frame.prot hwrite
      (retainPushStackState_stackPtr st obj)
      (retainPushStackState_cachePtr st obj)
      (retainPushStackState_scratch st obj)
    exact ⟨⟨hwf, hprot⟩, hwrite.trans hframe.cell⟩

private theorem parseLiteralRunAux_cell_content {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {m0 : Mem}
    (bs : Bytes) (objTrue objFalse objNull : ObjId) (orig : Nat) :
    ∀ (fuel i : Nat) (st : FusedDomState) (m : Mem)
      (refusal : ParserRefusal),
      M1DomCellFrame id m0 m st →
      ParseMethodCellFrame id m0
        (parseLiteralRunAux A bs objTrue objFalse objNull orig fuel i st m
          refusal) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i st m refusal hframe
      simp only [parseLiteralRunAux]
      exact hframe
  | succ fuel ih =>
      intro i st m refusal hframe
      simp only [parseLiteralRunAux]
      cases hlit : literalAtSource bs i objTrue objFalse objNull with
      | badLiteral off =>
          simp only [hlit]
          exact hframe
      | ok after obj =>
          simp only [hlit]
          have hpush := literalRunPush_cellContent hA hframe (obj := obj)
          cases hlp : literalRunPush A m st obj with
          | error e st' m' =>
              simp only [hlp] at hpush
              simp only [hlp]
              exact hpush
          | ok st' m' =>
              simp only [hlp] at hpush
              simp only [hlp]
              cases hnext : literalRunNext bs after with
              | cont k =>
                  simp only [hnext]
                  exact ih k st' m' refusal hpush
              | stop cursor =>
                  simp only [hnext]
                  exact hpush

theorem parseLiteralRunAdapter_cell_content {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {m0 : Mem}
    (objTrue objFalse objNull : ObjId) {s : ParserState}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parseLiteralRunAdapter A objTrue objFalse objNull s) := by
  unfold parseLiteralRunAdapter
  apply adaptParseMethodOutcome_cell_content
  unfold parseLiteralRunSource
  exact parseLiteralRunAux_cell_content hA s.doc objTrue objFalse objNull
    s.i (s.doc.size + 1) s.i s.snk s.mem s.refusal hframe.to_dom

theorem parseLiteralRunTotalAdapter_cell_content {A : AllocOp}
    (hA : A.Admissible) {id : AllocId} {m0 : Mem}
    (objTrue objFalse objNull : ObjId) {s : ParserState}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parseLiteralRunTotalAdapter A objTrue objFalse objNull s) := by
  unfold parseLiteralRunTotalAdapter
  by_cases hf : s.snk.base.frames = []
  · rw [if_pos hf]
    exact parseLiteralAdapter_cell_content hA objTrue objFalse objNull hframe
  · rw [if_neg hf]
    exact parseLiteralRunAdapter_cell_content hA objTrue objFalse objNull hframe

theorem sourceEmptyListAdapter_cell_content {E : Env} {id : AllocId}
    (s : ParserState) :
    (sourceEmptyListAdapter E s).1.mem.cells id = s.mem.cells id := by
  have hm := (sourceEmptyListAdapter_call E s).1.mem_eq
  rw [hm]

theorem sourceEmptyDictAdapter_cell_content {E : Env} {id : AllocId}
    (s : ParserState) :
    (sourceEmptyDictAdapter E s).1.mem.cells id = s.mem.cells id := by
  have hm := (sourceEmptyDictAdapter_call E s).1.mem_eq
  rw [hm]

theorem sourceEndAdapter_cell_content {S : Singletons} {A : AllocOp}
    {E : Env} {isObject : Bool} {id : AllocId} {s : ParserState}
    (hA : A.Admissible) (hframe : M1ParserFrame id s) (out : FusedEndResult)
    (h : sourceEndAdapter S A E isObject s = out) :
    EndResultCellContent id s.mem out :=
  sourceEndAdapter_preserves_cell_content hA hframe out h

/-! ## Generic source-operation content interface -/

/-- Cell-content preservation for every concrete operation of a
`ParserInvOps` instance, mirroring `SourceParserOpsFrame`. -/
structure SourceParserOpsCellContent (S : Singletons) (H : ParserInvOps S)
    (id : AllocId) : Prop where
  parseString : ∀ {s : ParserState} {b : Bool} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseString s b = r → ScanOutcomeCellContent id s.mem r
  parseNumber : ∀ {s : ParserState} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseNumber s = r → ScanOutcomeCellContent id s.mem r
  parseLiteral : ∀ {s : ParserState} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseLiteral s = r → ScanOutcomeCellContent id s.mem r
  parseLiteralRun : ∀ {s : ParserState} {r : ScanOutcome ParserState},
    M1ParserFrame id s →
    H.ops.parseLiteralRun s = r → ScanOutcomeCellContent id s.mem r
  newEmptyList : ∀ {s s' : ParserState} {built : Except Fail ObjId},
    M1ParserFrame id s →
    H.ops.newEmptyList s = (s', built) → s'.mem.cells id = s.mem.cells id
  newEmptyDict : ∀ {s s' : ParserState} {built : Except Fail ObjId},
    M1ParserFrame id s →
    H.ops.newEmptyDict s = (s', built) → s'.mem.cells id = s.mem.cells id
  endArray : ∀ {s : ParserState} {out : FusedEndResult},
    M1ParserFrame id s → H.ops.endArray s = out →
      EndResultCellContent id s.mem out
  endObject : ∀ {s : ParserState} {out : FusedEndResult},
    M1ParserFrame id s → H.ops.endObject s = out →
      EndResultCellContent id s.mem out
  rememberKey : ∀ (s : ParserState) (bytes : List UInt8) (len : Nat)
    (obj : ObjId), M1ParserFrame id s →
    (H.rememberKey s bytes len obj).mem.cells id = s.mem.cells id

private theorem combineOutcome {id : AllocId} {m0 : Mem} {s : ParserState}
    {r : ScanOutcome ParserState}
    (hframe : M1CellFrame id m0 s)
    (hp : ScanOutcomeProtected id r)
    (hc : ScanOutcomeCellContent id s.mem r) :
    ScanOutcomeCellFrame id m0 r := by
  cases r with
  | ok s1 => exact ⟨hp, hc.trans hframe.cell⟩
  | error s1 e => exact ⟨hp, hc.trans hframe.cell⟩
  | outOfFuel s1 => exact ⟨hp, hc.trans hframe.cell⟩

private theorem combineOutcomeCells {id : AllocId} {m0 : Mem}
    {r : ScanOutcome ParserState}
    (hp : ScanOutcomeProtected id r)
    (hc : ScanOutcomeCellContent id m0 r) :
    ScanOutcomeCellFrame id m0 r := by
  cases r with
  | ok s => exact ⟨hp, hc⟩
  | error s e => exact ⟨hp, hc⟩
  | outOfFuel s => exact ⟨hp, hc⟩

private theorem parseString_cellFrame_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} {b : Bool} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (H.ops.parseString s b) :=
  combineOutcome hframe (hPF.parseString hframe.frame rfl)
    (hPC.parseString hframe.frame rfl)

private theorem parseNumber_cellFrame_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (H.ops.parseNumber s) :=
  combineOutcome hframe (hPF.parseNumber hframe.frame rfl)
    (hPC.parseNumber hframe.frame rfl)

private theorem parseLiteral_cellFrame_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (H.ops.parseLiteral s) :=
  combineOutcome hframe (hPF.parseLiteral hframe.frame rfl)
    (hPC.parseLiteral hframe.frame rfl)

private theorem parseLiteralRun_cellFrame_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (H.ops.parseLiteralRun s) :=
  combineOutcome hframe (hPF.parseLiteralRun hframe.frame rfl)
    (hPC.parseLiteralRun hframe.frame rfl)

private theorem newEmptyList_cellFrame_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s s' : ParserState} {built : Except Fail ObjId}
    (hframe : M1CellFrame id m0 s)
    (h : H.ops.newEmptyList s = (s', built)) :
    M1CellFrame id m0 s' :=
  ⟨hPF.newEmptyList hframe.frame h,
   (hPC.newEmptyList hframe.frame h).trans hframe.cell⟩

private theorem newEmptyDict_cellFrame_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s s' : ParserState} {built : Except Fail ObjId}
    (hframe : M1CellFrame id m0 s)
    (h : H.ops.newEmptyDict s = (s', built)) :
    M1CellFrame id m0 s' :=
  ⟨hPF.newEmptyDict hframe.frame h,
   (hPC.newEmptyDict hframe.frame h).trans hframe.cell⟩

private theorem rememberKey_cellFrame_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (bytes : List UInt8) (len : Nat) (obj : ObjId)
    (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (H.rememberKey s bytes len obj) :=
  ⟨hPF.rememberKey bytes len obj hframe.frame,
   (hPC.rememberKey s bytes len obj hframe.frame).trans hframe.cell⟩

/-! ## Control-flow content helpers -/

private theorem parserSkipWs_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (parserSkipWs s) := by
  unfold parserSkipWs
  by_cases hi : s.i < s.n
  · rw [if_pos hi]
    exact M1CellFrame.of_state hframe rfl rfl rfl rfl
  · rw [if_neg hi]
    exact hframe

private theorem openState_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (openState s) := by
  unfold openState
  exact parserSkipWs_cell_content
    (M1CellFrame.of_state hframe rfl rfl rfl rfl)

private theorem sinkBeginCall_cell_content {id : AllocId} {m0 : Mem}
    {isObject : Bool} {s s' : ParserState} {res : Except Fail Unit}
    (hframe : M1CellFrame id m0 s)
    (h : sinkBeginCall isObject s = (s', res)) :
    M1CellFrame id m0 s' := by
  unfold sinkBeginCall at h
  cases hb : FusedBeginDenotes s.snk.base isObject with
  | error e =>
      simp only [hb] at h
      injection h with hs' _
      rw [← hs']
      exact hframe
  | ok b =>
      simp only [hb] at h
      injection h with hs' _
      rw [← hs']
      have hscr : b.scratch = s.snk.base.scratch := by
        unfold FusedBeginDenotes at hb
        by_cases hmax : s.snk.base.frames.length = maxFrames
        · simp [hmax] at hb
        · rw [if_neg hmax] at hb
          injection hb with hbeq
          rw [← hbeq]
      exact M1CellFrame.of_state hframe rfl rfl rfl hscr

private theorem sinkPushCachedCall_cellFrame {A : AllocOp} {id : AllocId}
    {m0 : Mem} (hA : A.Admissible)
    {s s' : ParserState} {obj : ObjId} {res : Except Fail Unit}
    (hframe : M1CellFrame id m0 s)
    (h : sinkPushCachedCall A s obj = (s', res)) :
    M1CellFrame id m0 s' := by
  unfold sinkPushCachedCall at h
  cases hden : FusedPushCachedDenotes A s.mem s.snk obj with
  | ok st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      have hfr := FusedPushCachedDenotes_preserves_frame_ok hA
        (hframe.frame : M1Frame id s.mem s.snk) hden
      have hce := FusedPushCachedDenotes_preserves_cell_content
        (A := A) (obj := obj) (id := id) hA
        (hframe.frame : M1Frame id s.mem s.snk)
      simp only [hden] at hce
      exact ⟨hfr, hce.trans hframe.cell⟩
  | error e st' m' =>
      simp only [hden] at h
      injection h with hs' _
      rw [← hs']
      have hfr := FusedPushCachedDenotes_preserves_frame_error
        (hframe.frame : M1Frame id s.mem s.snk) hden
      have hce := FusedPushCachedDenotes_preserves_cell_content
        (A := A) (obj := obj) (id := id) hA
        (hframe.frame : M1Frame id s.mem s.snk)
      simp only [hden] at hce
      exact ⟨hfr, hce.trans hframe.cell⟩

private theorem tryFailCall_cell_content {id : AllocId} {m0 : Mem}
    {call : ParserState → ParserState × Except Fail Unit}
    {k : ParserState → ScanOutcome ParserState} {s : ParserState}
    (hcall : ∀ {s' res}, call s = (s', res) → M1CellFrame id m0 s')
    (hk : ∀ {s1}, M1CellFrame id m0 s1 →
      ScanOutcomeCellFrame id m0 (k s1)) :
    ScanOutcomeCellFrame id m0 (tryFailCall call k s) := by
  unfold tryFailCall
  cases hc : call s with
  | mk s1 res =>
      have h1 := hcall hc
      cases res with
      | ok u =>
          cases u
          exact hk h1
      | error e =>
          exact h1

private theorem parserFailSource_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s)
    (reason offset : Nat) :
    M1CellFrame id m0 (parserFailSource s reason offset).1 :=
  M1CellFrame.of_state hframe rfl rfl rfl rfl

private theorem parserFailDepthSource_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s) (offset : Nat) :
    M1CellFrame id m0 (parserFailDepthSource s offset).1 :=
  M1CellFrame.of_state hframe rfl rfl rfl rfl

private theorem returnErrorOutcome_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s) (reason offset : Nat) :
    ScanOutcomeCellFrame id m0
      (returnErrorOutcome (parserFailSource s reason offset)) :=
  parserFailSource_cell_content hframe reason offset

private theorem returnErrorDepthOutcome_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s) (offset : Nat) :
    ScanOutcomeCellFrame id m0
      (returnErrorOutcome (parserFailDepthSource s offset)) :=
  parserFailDepthSource_cell_content hframe offset

private theorem failCallOutcome_cell_content {id : AllocId} {m0 : Mem}
    {r : ParserState × Except Fail Unit} (h : M1CellFrame id m0 r.1) :
    ScanOutcomeCellFrame id m0 (failCallOutcome r) := by
  unfold failCallOutcome
  cases r with
  | mk s1 res =>
      dsimp only at h ⊢
      cases res with
      | ok u =>
          cases u
          exact h
      | error e => exact h

private theorem applyEndResult_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} {out : FusedEndResult}
    (hcellIn : M1CellFrame id m0 s)
    (hc : EndResultCellContent id s.mem out) :
    ScanOutcomeCellContent id m0 (applyEndResult s out) := by
  cases out with
  | ok st' m' =>
      dsimp only [EndResultCellContent] at hc
      change m'.cells id = m0.cells id
      exact hc.trans hcellIn.cell
  | error e st' m' =>
      dsimp only [EndResultCellContent] at hc
      change m'.cells id = m0.cells id
      exact hc.trans hcellIn.cell

private theorem pushBuiltDom_cell_content {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hA : H.A.Admissible)
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id) (isDict : Bool)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (pushBuiltDom H.ops H.A H.E isDict s).1 := by
  cases isDict with
  | true =>
      unfold pushBuiltDom
      dsimp only
      cases hnew : H.ops.newEmptyDict s with
      | mk s1 built =>
          have h1 := newEmptyDict_cellFrame_of_ops hPF hPC hframe hnew
          cases hpb : sinkPushBuiltCall H.A H.E s1 built with
          | mk s2 res =>
              dsimp only
              exact sinkPushBuiltCall_cellFrame (A := H.A) (E := H.E)
                (id := id) (m0 := m0) hA h1 hpb
  | false =>
      unfold pushBuiltDom
      dsimp only
      cases hnew : H.ops.newEmptyList s with
      | mk s1 built =>
          have h1 := newEmptyList_cellFrame_of_ops hPF hPC hframe hnew
          cases hpb : sinkPushBuiltCall H.A H.E s1 built with
          | mk s2 res =>
              dsimp only
              exact sinkPushBuiltCall_cellFrame (A := H.A) (E := H.E)
                (id := id) (m0 := m0) hA h1 hpb

private theorem arraySlowTailInv_cell_content {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    LoopStepCellFrame id m0 (arraySlowTailInv H s) := by
  unfold arraySlowTailInv
  dsimp only
  generalize hs_ws : parserSkipWs s = s_ws
  have hws : M1CellFrame id m0 s_ws := by
    rw [← hs_ws]
    exact parserSkipWs_cell_content hframe
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x5D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1CellFrame id m0 { s_ws with i := s_ws.i + 1 } :=
      M1CellFrame.of_state hws rfl rfl rfl rfl
    exact combineOutcomeCells
      (applyEndResult_protected (hPF.endArray h2.frame rfl))
      (applyEndResult_cell_content h2 (hPC.endArray h2.frame rfl))
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      exact parserSkipWs_cell_content
        (M1CellFrame.of_state hws rfl rfl rfl rfl)
    · rw [if_neg hcomma]
      exact returnErrorOutcome_cell_content hws sinkReasonExpectedComma s_ws.i

private theorem arrayTailChoiceInv_cell_content {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    LoopStepCellFrame id m0 (arrayTailChoiceInv H s) := by
  unfold arrayTailChoiceInv
  dsimp only
  generalize hvi : s.i = vi
  by_cases hclose : vi < s.n ∧ s.doc[vi]? = some 0x5D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1CellFrame id m0 { s with i := vi + 1 } :=
      M1CellFrame.of_state hframe rfl rfl rfl rfl
    exact combineOutcomeCells
      (applyEndResult_protected (hPF.endArray h2.frame rfl))
      (applyEndResult_cell_content h2 (hPC.endArray h2.frame rfl))
  · rw [if_neg hclose]
    by_cases hcomma : vi < s.n ∧ s.doc[vi]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      exact parserSkipWs_cell_content
        (M1CellFrame.of_state hframe rfl rfl rfl rfl)
    · rw [if_neg hcomma]
      exact arraySlowTailInv_cell_content hPF hPC hframe

private theorem objectSlowTailInv_cell_content {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    LoopStepCellFrame id m0 (objectSlowTailInv H s) := by
  unfold objectSlowTailInv
  dsimp only
  generalize hs_ws : parserSkipWs s = s_ws
  have hws : M1CellFrame id m0 s_ws := by
    rw [← hs_ws]
    exact parserSkipWs_cell_content hframe
  by_cases hclose : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x7D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1CellFrame id m0 { s_ws with i := s_ws.i + 1 } :=
      M1CellFrame.of_state hws rfl rfl rfl rfl
    exact combineOutcomeCells
      (applyEndResult_protected (hPF.endObject h2.frame rfl))
      (applyEndResult_cell_content h2 (hPC.endObject h2.frame rfl))
  · rw [if_neg hclose]
    by_cases hcomma : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      generalize hs2 :
          parserSkipWs { s_ws with i := s_ws.i + 1 } = s2
      have h2 : M1CellFrame id m0 s2 := by
        rw [← hs2]
        exact parserSkipWs_cell_content
          (M1CellFrame.of_state hws rfl rfl rfl rfl)
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        exact h2
      · rw [if_neg hq]
        exact returnErrorOutcome_cell_content h2 sinkReasonUnexpectedByte s2.i
    · rw [if_neg hcomma]
      exact returnErrorOutcome_cell_content hws sinkReasonExpectedComma s_ws.i

private theorem objectTailChoiceInv_cell_content {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    LoopStepCellFrame id m0 (objectTailChoiceInv H s) := by
  unfold objectTailChoiceInv
  dsimp only
  generalize hvi : s.i = vi
  by_cases hclose : vi < s.n ∧ s.doc[vi]? = some 0x7D
  · rw [if_pos hclose]
    try dsimp only
    have h2 : M1CellFrame id m0 { s with i := vi + 1 } :=
      M1CellFrame.of_state hframe rfl rfl rfl rfl
    exact combineOutcomeCells
      (applyEndResult_protected (hPF.endObject h2.frame rfl))
      (applyEndResult_cell_content h2 (hPC.endObject h2.frame rfl))
  · rw [if_neg hclose]
    by_cases hcomma : vi < s.n ∧ s.doc[vi]? = some 0x2C
    · rw [if_pos hcomma]
      try dsimp only
      generalize hs2 : parserSkipWs { s with i := vi + 1 } = s2
      have h2 : M1CellFrame id m0 s2 := by
        rw [← hs2]
        exact parserSkipWs_cell_content
          (M1CellFrame.of_state hframe rfl rfl rfl rfl)
      by_cases hq : s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22
      · rw [if_pos hq]
        exact h2
      · rw [if_neg hq]
        exact returnErrorOutcome_cell_content h2 sinkReasonUnexpectedByte s2.i
    · rw [if_neg hcomma]
      exact objectSlowTailInv_cell_content hPF hPC hframe

private theorem parseObjectColon_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (parseObjectColon s) := by
  unfold parseObjectColon
  dsimp only
  generalize hki : s.i = ki
  by_cases hc : ki < s.n ∧ s.doc[ki]? = some 0x3A
  · rw [if_pos hc]
    exact M1CellFrame.of_state hframe rfl rfl rfl rfl
  · rw [if_neg hc]
    try dsimp only
    generalize hs_ws : parserSkipWs s = s_ws
    have hws : M1CellFrame id m0 s_ws := by
      rw [← hs_ws]
      exact parserSkipWs_cell_content hframe
    by_cases hc2 : s_ws.i < s_ws.n ∧ s_ws.doc[s_ws.i]? = some 0x3A
    · rw [if_pos hc2]
      exact M1CellFrame.of_state hws rfl rfl rfl rfl
    · rw [if_neg hc2]
      exact returnErrorOutcome_cell_content hws sinkReasonExpectedColon s_ws.i

private theorem parseObjectKeyInv_cell_content {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hA : H.A.Admissible) (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    (s : ParserState) (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (parseObjectKeyInv H s) := by
  unfold parseObjectKeyInv
  dsimp only
  by_cases hcond : s.keyCache.enabled ∧ s.i + 2 < s.n ∧
      s.doc[s.i]? = some 0x22 ∧ s.doc[s.i + 2]? = some 0x22
  · rw [if_pos hcond]
    try dsimp only
    cases hb : s.doc[s.i + 1]? with
    | none =>
        try dsimp only
        exact parseString_cellFrame_of_ops hPF hPC hframe
    | some kc =>
        try dsimp only
        by_cases hkcCond : 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧
            kc ≠ 0x22 ∧ kc ≠ 0x5C
        · rw [if_pos hkcCond]
          try dsimp only
          cases hlook : keyCacheLookup s.keyCache [kc] 1 with
          | mk opt kc2 =>
              try dsimp only
              have hframeLook : M1CellFrame id m0
                  { s with keyCache := kc2 } :=
                M1CellFrame.of_state hframe rfl rfl rfl rfl
              cases opt with
              | none =>
                  try dsimp only
                  exact parseString_cellFrame_of_ops hPF hPC hframeLook
              | some key =>
                  try dsimp only
                  cases hpc : sinkPushCachedCall H.A
                      { s with keyCache := kc2 } key with
                  | mk s1 res =>
                      have h1 : M1CellFrame id m0 s1 :=
                        sinkPushCachedCall_cellFrame (A := H.A) (id := id)
                          (m0 := m0) hA hframeLook hpc
                      try dsimp only
                      cases res with
                      | error e =>
                          try dsimp only
                          exact h1
                      | ok u =>
                          cases u
                          try dsimp only
                          by_cases hcu : parserCacheUsable s1 = true
                          · rw [if_pos hcu]
                            have hrem := rememberKey_cellFrame_of_ops hPF hPC
                              [kc] 1 key h1
                            exact M1CellFrame.of_state hrem rfl rfl rfl rfl
                          · rw [if_neg hcu]
                            exact M1CellFrame.of_state h1 rfl rfl rfl rfl
        · rw [if_neg hkcCond]
          exact parseString_cellFrame_of_ops hPF hPC hframe
  · rw [if_neg hcond]
    exact parseString_cellFrame_of_ops hPF hPC hframe

private theorem composedAux_cell_content {S : Singletons} {H : ParserInvOps S}
    {id : AllocId} {m0 : Mem} (hA : H.A.Admissible)
    (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id) :
    ∀ (fuel : Nat),
      (∀ (depth : Nat) (s : ParserState), M1CellFrame id m0 s →
        ScanOutcomeCellFrame id m0 (parseValueHereAuxInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1CellFrame id m0 s →
        ScanOutcomeCellFrame id m0 (parseArrayAuxInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1CellFrame id m0 s →
        ScanOutcomeCellFrame id m0 (parseArrayLoopInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1CellFrame id m0 s →
        ScanOutcomeCellFrame id m0 (parseObjectAuxInv H fuel depth s)) ∧
      (∀ (depth : Nat) (s : ParserState), M1CellFrame id m0 s →
        ScanOutcomeCellFrame id m0 (parseObjectLoopInv H fuel depth s)) := by
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        intro depth s hframe <;>
        simp only [parseValueHereAuxInv, parseArrayAuxInv, parseArrayLoopInv,
          parseObjectAuxInv, parseObjectLoopInv] <;>
        exact hframe
  | succ f ih =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro depth s hframe
        simp only [parseValueHereAuxInv]
        by_cases hge : s.i ≥ s.n
        · rw [if_pos hge]
          exact returnErrorOutcome_cell_content hframe sinkReasonUnexpectedByte s.i
        · rw [if_neg hge]
          cases hdoc : s.doc[s.i]? with
          | none =>
              exact returnErrorOutcome_cell_content hframe
                sinkReasonUnexpectedByte s.i
          | some b =>
              dsimp only
              by_cases hobj : b = 0x7B
              · rw [if_pos hobj]
                by_cases hdep : depth ≥ sinkMaxDepth
                · rw [if_pos hdep]
                  exact returnErrorDepthOutcome_cell_content hframe s.i
                · rw [if_neg hdep]
                  by_cases hempty : s.i + 1 < s.n ∧
                      s.doc[s.i + 1]? = some 0x7D
                  · rw [if_pos hempty]
                    have hframeI : M1CellFrame id m0 { s with i := s.i + 2 } :=
                      M1CellFrame.of_state hframe rfl rfl rfl rfl
                    exact failCallOutcome_cell_content
                      (pushBuiltDom_cell_content hA hPF hPC true hframeI)
                  · rw [if_neg hempty]
                    exact ih.2.2.2.1 depth s hframe
              · rw [if_neg hobj]
                by_cases harr : b = 0x5B
                · rw [if_pos harr]
                  by_cases hdep : depth ≥ sinkMaxDepth
                  · rw [if_pos hdep]
                    exact returnErrorDepthOutcome_cell_content hframe s.i
                  · rw [if_neg hdep]
                    by_cases hempty : s.i + 1 < s.n ∧
                        s.doc[s.i + 1]? = some 0x5D
                    · rw [if_pos hempty]
                      have hframeI : M1CellFrame id m0 { s with i := s.i + 2 } :=
                        M1CellFrame.of_state hframe rfl rfl rfl rfl
                      exact failCallOutcome_cell_content
                        (pushBuiltDom_cell_content hA hPF hPC false hframeI)
                    · rw [if_neg hempty]
                      exact ih.2.1 depth s hframe
                · rw [if_neg harr]
                  by_cases hstr : b = 0x22
                  · rw [if_pos hstr]
                    exact parseString_cellFrame_of_ops hPF hPC hframe
                  · rw [if_neg hstr]
                    by_cases hneg : b = 0x2D
                    · rw [if_pos hneg]
                      exact parseNumber_cellFrame_of_ops hPF hPC hframe
                    · rw [if_neg hneg]
                      by_cases hdig : 0x30 ≤ b ∧ b ≤ 0x39
                      · rw [if_pos hdig]
                        exact parseNumber_cellFrame_of_ops hPF hPC hframe
                      · rw [if_neg hdig]
                        by_cases hlit : b = 0x74 ∨ b = 0x66 ∨ b = 0x6E
                        · rw [if_pos hlit]
                          exact parseLiteral_cellFrame_of_ops hPF hPC hframe
                        · rw [if_neg hlit]
                          exact returnErrorOutcome_cell_content hframe
                            sinkReasonUnexpectedByte s.i
      · intro depth s hframe
        simp only [parseArrayAuxInv]
        generalize hos : openState s = s1
        have h1 : M1CellFrame id m0 s1 := by
          rw [← hos]
          exact openState_cell_content hframe
        by_cases hempty : s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D
        · rw [if_pos hempty]
          have hframeI : M1CellFrame id m0 { s1 with i := s1.i + 1 } :=
            M1CellFrame.of_state h1 rfl rfl rfl rfl
          exact failCallOutcome_cell_content
            (pushBuiltDom_cell_content hA hPF hPC false hframeI)
        · rw [if_neg hempty]
          exact tryFailCall_cell_content
            (fun {s' res} hcall => sinkBeginCall_cell_content h1 hcall)
            (fun {s2} h2 => ih.2.2.1 depth s2 h2)
      · intro depth s hframe
        simp only [parseArrayLoopInv]
        generalize hli : s.i = li
        by_cases hge : li ≥ s.n
        · rw [if_pos hge]
          exact returnErrorOutcome_cell_content hframe
            sinkReasonUnexpectedByte li
        · rw [if_neg hge]
          cases hdoc : s.doc[li]? with
          | none =>
              exact returnErrorOutcome_cell_content hframe
                sinkReasonUnexpectedByte li
          | some lead =>
              try dsimp only
              have hafterCell : ScanOutcomeCellFrame id m0
                  (if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
                     H.ops.parseLiteralRun s
                   else if lead = 0x2D then H.ops.parseNumber s
                   else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
                   else if lead = 0x22 then H.ops.parseString s false
                   else if lead = 0x7B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x7D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E true { s with i := li + 2 })
                     else parseObjectAuxInv H f (depth + 1) s
                   else if lead = 0x5B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x5D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E false { s with i := li + 2 })
                     else parseArrayAuxInv H f (depth + 1) s
                   else
                     returnErrorOutcome
                       (parserFailSource s sinkReasonUnexpectedByte li)) := by
                by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E
                · rw [if_pos hlit]
                  exact parseLiteralRun_cellFrame_of_ops hPF hPC hframe
                · rw [if_neg hlit]
                  by_cases hneg : lead = 0x2D
                  · rw [if_pos hneg]
                    exact parseNumber_cellFrame_of_ops hPF hPC hframe
                  · rw [if_neg hneg]
                    by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
                    · rw [if_pos hdig]
                      exact parseNumber_cellFrame_of_ops hPF hPC hframe
                    · rw [if_neg hdig]
                      by_cases hstr : lead = 0x22
                      · rw [if_pos hstr]
                        exact parseString_cellFrame_of_ops hPF hPC hframe
                      · rw [if_neg hstr]
                        by_cases hobj : lead = 0x7B
                        · rw [if_pos hobj]
                          by_cases hdep : depth + 1 ≥ sinkMaxDepth
                          · rw [if_pos hdep]
                            exact returnErrorDepthOutcome_cell_content hframe li
                          · rw [if_neg hdep]
                            by_cases hempty : li + 1 < s.n ∧
                                s.doc[li + 1]? = some 0x7D
                            · rw [if_pos hempty]
                              have hframeI : M1CellFrame id m0
                                  { s with i := li + 2 } :=
                                M1CellFrame.of_state hframe rfl rfl rfl rfl
                              exact failCallOutcome_cell_content
                                (pushBuiltDom_cell_content hA hPF hPC true hframeI)
                            · rw [if_neg hempty]
                              exact ih.2.2.2.1 (depth + 1) s hframe
                        · rw [if_neg hobj]
                          by_cases harr : lead = 0x5B
                          · rw [if_pos harr]
                            by_cases hdep : depth + 1 ≥ sinkMaxDepth
                            · rw [if_pos hdep]
                              exact returnErrorDepthOutcome_cell_content hframe li
                            · rw [if_neg hdep]
                              by_cases hempty : li + 1 < s.n ∧
                                  s.doc[li + 1]? = some 0x5D
                              · rw [if_pos hempty]
                                have hframeI : M1CellFrame id m0
                                    { s with i := li + 2 } :=
                                  M1CellFrame.of_state hframe rfl rfl rfl rfl
                                exact failCallOutcome_cell_content
                                  (pushBuiltDom_cell_content hA hPF hPC false hframeI)
                              · rw [if_neg hempty]
                                exact ih.2.1 (depth + 1) s hframe
                          · rw [if_neg harr]
                            exact returnErrorOutcome_cell_content hframe
                              sinkReasonUnexpectedByte li
              have htailAll : ∀ s1, M1CellFrame id m0 s1 →
                  ScanOutcomeCellFrame id m0
                    (match arrayTailChoiceInv H s1 with
                     | .cont s2 => parseArrayLoopInv H f depth s2
                     | .finish out => out) := by
                intro s1 h1
                have htailCell :=
                  arrayTailChoiceInv_cell_content hPF hPC h1
                cases htail : arrayTailChoiceInv H s1 with
                | finish out =>
                    rw [htail] at htailCell
                    exact htailCell
                | cont s2 =>
                    rw [htail] at htailCell
                    exact ih.2.2.1 depth s2 htailCell
              cases hval :
                  (if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
                     H.ops.parseLiteralRun s
                   else if lead = 0x2D then H.ops.parseNumber s
                   else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
                   else if lead = 0x22 then H.ops.parseString s false
                   else if lead = 0x7B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x7D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E true { s with i := li + 2 })
                     else parseObjectAuxInv H f (depth + 1) s
                   else if lead = 0x5B then
                     if depth + 1 ≥ sinkMaxDepth then
                       returnErrorOutcome (parserFailDepthSource s li)
                     else if li + 1 < s.n ∧
                         s.doc[li + 1]? = some 0x5D then
                       failCallOutcome
                         (pushBuiltDom H.ops H.A H.E false { s with i := li + 2 })
                     else parseArrayAuxInv H f (depth + 1) s
                   else
                     returnErrorOutcome
                       (parserFailSource s sinkReasonUnexpectedByte li)) with
              | ok s1 =>
                  rw [hval] at hafterCell
                  try dsimp only
                  have ha : M1CellFrame id m0 s1 := hafterCell
                  exact htailAll s1 ha
              | error s1 e =>
                  rw [hval] at hafterCell
                  try dsimp only
                  exact hafterCell
              | outOfFuel s1 =>
                  rw [hval] at hafterCell
                  try dsimp only
                  exact hafterCell
      · intro depth s hframe
        simp only [parseObjectAuxInv]
        generalize hos : openState s = s1
        have h1 : M1CellFrame id m0 s1 := by
          rw [← hos]
          exact openState_cell_content hframe
        by_cases hge : s1.i ≥ s1.n
        · rw [if_pos hge]
          exact returnErrorOutcome_cell_content h1 sinkReasonUnexpectedByte s1.i
        · rw [if_neg hge]
          by_cases hclose : s1.doc[s1.i]? = some 0x7D
          · rw [if_pos hclose]
            have hframeI : M1CellFrame id m0 { s1 with i := s1.i + 1 } :=
              M1CellFrame.of_state h1 rfl rfl rfl rfl
            exact failCallOutcome_cell_content
              (pushBuiltDom_cell_content hA hPF hPC true hframeI)
          · rw [if_neg hclose]
            by_cases hquote : s1.doc[s1.i]? = some 0x22
            · rw [if_pos hquote]
              exact tryFailCall_cell_content
                (fun {s' res} hcall => sinkBeginCall_cell_content h1 hcall)
                (fun {s2} h2 => ih.2.2.2.2 depth s2 h2)
            · rw [if_neg hquote]
              exact returnErrorOutcome_cell_content h1
                sinkReasonUnexpectedByte s1.i
      · intro depth s hframe
        simp only [parseObjectLoopInv]
        have hkeyCell := parseObjectKeyInv_cell_content hA hPF hPC s hframe
        cases hkey : parseObjectKeyInv H s with
        | error s1 e =>
            rw [hkey] at hkeyCell
            try dsimp only
            exact hkeyCell
        | outOfFuel s1 =>
            rw [hkey] at hkeyCell
            try dsimp only
            exact hkeyCell
        | ok s_key =>
            rw [hkey] at hkeyCell
            try dsimp only
            have hcolonCell := parseObjectColon_cell_content hkeyCell
            cases hcolon : parseObjectColon s_key with
            | error s1 e =>
                rw [hcolon] at hcolonCell
                try dsimp only
                exact hcolonCell
            | outOfFuel s1 =>
                rw [hcolon] at hcolonCell
                try dsimp only
                exact hcolonCell
            | ok s_colon =>
                rw [hcolon] at hcolonCell
                try dsimp only
                generalize hs_ws : parserSkipWs s_colon = s_ws
                have hws : M1CellFrame id m0 s_ws := by
                  rw [← hs_ws]
                  exact parserSkipWs_cell_content hcolonCell
                generalize hli : s_ws.i = li
                by_cases hge : li ≥ s_ws.n
                · rw [if_pos hge]
                  exact returnErrorOutcome_cell_content hws
                    sinkReasonUnexpectedByte li
                · rw [if_neg hge]
                  cases hdoc : s_ws.doc[li]? with
                  | none =>
                      exact returnErrorOutcome_cell_content hws
                        sinkReasonUnexpectedByte li
                  | some lead =>
                      try dsimp only
                      have hafterCell :
                          ScanOutcomeCellFrame id m0
                            (if lead = 0x22 then H.ops.parseString s_ws false
                             else if lead = 0x2D then H.ops.parseNumber s_ws
                             else if 0x30 ≤ lead ∧ lead ≤ 0x39 then
                               H.ops.parseNumber s_ws
                             else if lead = 0x74 ∨ lead = 0x66 ∨
                                 lead = 0x6E then
                               H.ops.parseLiteral s_ws
                             else if lead = 0x7B then
                               if depth + 1 ≥ sinkMaxDepth then
                                 returnErrorOutcome
                                   (parserFailDepthSource s_ws li)
                               else if li + 1 < s_ws.n ∧
                                   s_ws.doc[li + 1]? = some 0x7D then
                                 failCallOutcome
                                   (pushBuiltDom H.ops H.A H.E true
                                     { s_ws with i := li + 2 })
                               else parseObjectAuxInv H f (depth + 1) s_ws
                             else if lead = 0x5B then
                               if depth + 1 ≥ sinkMaxDepth then
                                 returnErrorOutcome
                                   (parserFailDepthSource s_ws li)
                               else if li + 1 < s_ws.n ∧
                                   s_ws.doc[li + 1]? = some 0x5D then
                                 failCallOutcome
                                   (pushBuiltDom H.ops H.A H.E false
                                     { s_ws with i := li + 2 })
                               else parseArrayAuxInv H f (depth + 1) s_ws
                             else
                               returnErrorOutcome
                                 (parserFailSource s_ws
                                   sinkReasonUnexpectedByte li)) := by
                        by_cases hstr : lead = 0x22
                        · rw [if_pos hstr]
                          exact parseString_cellFrame_of_ops hPF hPC hws
                        · rw [if_neg hstr]
                          by_cases hneg : lead = 0x2D
                          · rw [if_pos hneg]
                            exact parseNumber_cellFrame_of_ops hPF hPC hws
                          · rw [if_neg hneg]
                            by_cases hdig : 0x30 ≤ lead ∧ lead ≤ 0x39
                            · rw [if_pos hdig]
                              exact parseNumber_cellFrame_of_ops hPF hPC hws
                            · rw [if_neg hdig]
                              by_cases hlit : lead = 0x74 ∨ lead = 0x66 ∨
                                  lead = 0x6E
                              · rw [if_pos hlit]
                                exact parseLiteral_cellFrame_of_ops hPF hPC hws
                              · rw [if_neg hlit]
                                by_cases hobj : lead = 0x7B
                                · rw [if_pos hobj]
                                  by_cases hdep : depth + 1 ≥ sinkMaxDepth
                                  · rw [if_pos hdep]
                                    exact returnErrorDepthOutcome_cell_content hws li
                                  · rw [if_neg hdep]
                                    by_cases hempty : li + 1 < s_ws.n ∧
                                        s_ws.doc[li + 1]? = some 0x7D
                                    · rw [if_pos hempty]
                                      have hframeI : M1CellFrame id m0
                                          { s_ws with i := li + 2 } :=
                                        M1CellFrame.of_state hws rfl rfl rfl rfl
                                      exact failCallOutcome_cell_content
                                        (pushBuiltDom_cell_content hA hPF hPC true
                                          hframeI)
                                    · rw [if_neg hempty]
                                      exact ih.2.2.2.1 (depth + 1) s_ws hws
                                · rw [if_neg hobj]
                                  by_cases harr : lead = 0x5B
                                  · rw [if_pos harr]
                                    by_cases hdep : depth + 1 ≥ sinkMaxDepth
                                    · rw [if_pos hdep]
                                      exact returnErrorDepthOutcome_cell_content
                                        hws li
                                    · rw [if_neg hdep]
                                      by_cases hempty : li + 1 < s_ws.n ∧
                                          s_ws.doc[li + 1]? = some 0x5D
                                      · rw [if_pos hempty]
                                        have hframeI : M1CellFrame id m0
                                            { s_ws with i := li + 2 } :=
                                          M1CellFrame.of_state hws rfl rfl rfl rfl
                                        exact failCallOutcome_cell_content
                                          (pushBuiltDom_cell_content hA hPF hPC false
                                            hframeI)
                                      · rw [if_neg hempty]
                                        exact ih.2.1 (depth + 1) s_ws hws
                                  · rw [if_neg harr]
                                    exact returnErrorOutcome_cell_content hws
                                      sinkReasonUnexpectedByte li
                      have htailAll : ∀ s1, M1CellFrame id m0 s1 →
                          ScanOutcomeCellFrame id m0
                            (match objectTailChoiceInv H s1 with
                             | .cont s2 => parseObjectLoopInv H f depth s2
                             | .finish out => out) := by
                        intro s1 h1
                        have htailCell :=
                          objectTailChoiceInv_cell_content hPF hPC h1
                        cases htail : objectTailChoiceInv H s1 with
                        | finish out =>
                            rw [htail] at htailCell
                            exact htailCell
                        | cont s2 =>
                            rw [htail] at htailCell
                            exact ih.2.2.2.2 depth s2 htailCell
                      cases hval :
                          (if lead = 0x22 then H.ops.parseString s_ws false
                           else if lead = 0x2D then H.ops.parseNumber s_ws
                           else if 0x30 ≤ lead ∧ lead ≤ 0x39 then
                             H.ops.parseNumber s_ws
                           else if lead = 0x74 ∨ lead = 0x66 ∨
                               lead = 0x6E then
                             H.ops.parseLiteral s_ws
                           else if lead = 0x7B then
                             if depth + 1 ≥ sinkMaxDepth then
                               returnErrorOutcome
                                 (parserFailDepthSource s_ws li)
                             else if li + 1 < s_ws.n ∧
                                 s_ws.doc[li + 1]? = some 0x7D then
                               failCallOutcome
                                 (pushBuiltDom H.ops H.A H.E true
                                   { s_ws with i := li + 2 })
                             else parseObjectAuxInv H f (depth + 1) s_ws
                           else if lead = 0x5B then
                             if depth + 1 ≥ sinkMaxDepth then
                               returnErrorOutcome
                                 (parserFailDepthSource s_ws li)
                             else if li + 1 < s_ws.n ∧
                                 s_ws.doc[li + 1]? = some 0x5D then
                               failCallOutcome
                                 (pushBuiltDom H.ops H.A H.E false
                                   { s_ws with i := li + 2 })
                             else parseArrayAuxInv H f (depth + 1) s_ws
                           else
                             returnErrorOutcome
                               (parserFailSource s_ws
                                 sinkReasonUnexpectedByte li)) with
                      | ok s1 =>
                          rw [hval] at hafterCell
                          try dsimp only
                          have ha : M1CellFrame id m0 s1 := hafterCell
                          exact htailAll s1 ha
                      | error s1 e =>
                          rw [hval] at hafterCell
                          try dsimp only
                          exact hafterCell
                      | outOfFuel s1 =>
                          rw [hval] at hafterCell
                          try dsimp only
                          exact hafterCell

theorem sourceFullInvOps_cellContent {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible)
    (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) {id : AllocId} :
    SourceParserOpsCellContent S (sourceFullInvOps S A E hA hL hU) id := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s b r hframe h
    have h' : parseStringSource (sourceStringEffects S A E) s b = r := by
      simpa [sourceFullInvOps, sourceFullOps, parseStringSourceAdapter] using h
    rw [← h']
    have hframe0 : M1CellFrame id s.mem s := ⟨hframe, rfl⟩
    exact parseStringSource_cell_content (S := S)
      (effects := sourceStringEffects S A E) (id := id) hA
      (sourceStringEffects_protected (S := S) (A := A) (E := E) hA
        (id := id))
      (sourceStringEffects_cellContent (S := S) (A := A) (E := E) hA
        (id := id))
      b hframe0
  · intro s r hframe h
    have h' : parseNumberSource (sourceNumberEffects S A E) s = r := by
      simpa [sourceFullInvOps, sourceFullOps, parseNumberSourceAdapter] using h
    rw [← h']
    have hframe0 : M1CellFrame id s.mem s := ⟨hframe, rfl⟩
    exact parseNumberSource_cell_content (S := S) (A := A) (E := E)
      (id := id) hA hframe0
  · intro s r hframe h
    have h' : parseLiteralAdapter A S.true S.false S.none s = r := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    rw [← h']
    have hframe0 : M1CellFrame id s.mem s := ⟨hframe, rfl⟩
    exact scanOutcomeCellFrame_cells
      (parseLiteralAdapter_cell_content (A := A) hA S.true S.false S.none
        (hframe := hframe0))
  · intro s r hframe h
    have h' : parseLiteralRunTotalAdapter A S.true S.false S.none s = r := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    rw [← h']
    have hframe0 : M1CellFrame id s.mem s := ⟨hframe, rfl⟩
    exact scanOutcomeCellFrame_cells
      (parseLiteralRunTotalAdapter_cell_content (A := A) hA S.true S.false
        S.none (hframe := hframe0))
  · intro s s' built hframe h
    have h' : sourceEmptyListAdapter E s = (s', built) := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have hs' : s' = (sourceEmptyListAdapter E s).1 := by
      exact (congrArg Prod.fst h').symm
    rw [hs']
    exact sourceEmptyListAdapter_cell_content (E := E) (id := id) s
  · intro s s' built hframe h
    have h' : sourceEmptyDictAdapter E s = (s', built) := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have hs' : s' = (sourceEmptyDictAdapter E s).1 := by
      exact (congrArg Prod.fst h').symm
    rw [hs']
    exact sourceEmptyDictAdapter_cell_content (E := E) (id := id) s
  · intro s out hframe h
    have h' : sourceEndArrayAdapter S A E s = out := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have h'' : sourceEndAdapter S A E false s = out := by
      simpa [sourceEndArrayAdapter] using h'
    exact sourceEndAdapter_preserves_cell_content hA hframe out h''
  · intro s out hframe h
    have h' : sourceEndObjectAdapter S A E s = out := by
      simpa [sourceFullInvOps, sourceFullOps] using h
    have h'' : sourceEndAdapter S A E true s = out := by
      simpa [sourceEndObjectAdapter] using h'
    exact sourceEndAdapter_preserves_cell_content hA hframe out h''
  · intro s bytes len obj hframe
    exact parserRememberKeyInv_preserves_cell_content hA hframe bytes len obj

private theorem scanOutcomeCellContent_state {id : AllocId} {m0 : Mem}
    {r : ScanOutcome ParserState} (h : ScanOutcomeCellContent id m0 r) :
    r.state.mem.cells id = m0.cells id := by
  cases r with
  | ok s => exact h
  | error s e => exact h
  | outOfFuel s => exact h

private theorem parserRunInitInv_cell_content {id : AllocId} {m0 : Mem}
    {s : ParserState} (hframe : M1CellFrame id m0 s) :
    M1CellFrame id m0 (parserRunInitInv s) := by
  unfold parserRunInitInv
  exact parserSkipWs_cell_content
    (M1CellFrame.of_state hframe rfl rfl rfl rfl)

private theorem parserRunSourceInv_cellFrame {S : Singletons} {A : AllocOp}
    {E : Env} (hA : A.Admissible)
    (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {id : AllocId} {m0 : Mem} {s : ParserState}
    (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0
      (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s) := by
  unfold parserRunSourceInv
  dsimp only
  have hinit : M1CellFrame id m0 (parserRunInitInv s) :=
    parserRunInitInv_cell_content hframe
  have hPF : SourceParserOpsFrame S (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_frame (S := S) (A := A) (E := E) hA hL hU (id := id)
  have hPC : SourceParserOpsCellContent S
      (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_cellContent (S := S) (A := A) (E := E) hA hL hU
      (id := id)
  have hval : ScanOutcomeCellFrame id m0
      (parseValueHereSourceInv (sourceFullInvOps S A E hA hL hU) 0
        (parserRunInitInv s)) := by
    unfold parseValueHereSourceInv
    exact (composedAux_cell_content (id := id) (m0 := m0) hA hPF hPC
      (2 * ((parserRunInitInv s).n - (parserRunInitInv s).i + 1) + 1)).1
      0 (parserRunInitInv s) hinit
  cases hstep : parseValueHereSourceInv (sourceFullInvOps S A E hA hL hU) 0
      (parserRunInitInv s) with
  | error s4 e =>
      rw [hstep] at hval
      exact hval
  | outOfFuel s4 =>
      rw [hstep] at hval
      exact hval
  | ok s4 =>
      rw [hstep] at hval
      dsimp only
      by_cases htrail : (parserSkipWs s4).i < (parserSkipWs s4).n
      · rw [if_pos htrail]
        exact returnErrorOutcome_cell_content
          (parserSkipWs_cell_content hval)
          sinkReasonTrailingData (parserSkipWs s4).i
      · rw [if_neg htrail]
        exact parserSkipWs_cell_content hval

theorem parseValueHereSourceInv_cell_content_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hA : H.A.Admissible) (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    (depth : Nat) {s : ParserState} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (parseValueHereSourceInv H depth s) := by
  unfold parseValueHereSourceInv
  exact (composedAux_cell_content (id := id) (m0 := m0) hA hPF hPC
    (2 * (s.n - s.i + 1) + 1)).1 depth s hframe

theorem parseArraySourceInv_cell_content_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hA : H.A.Admissible) (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    (depth : Nat) {s : ParserState} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (parseArraySourceInv H depth s) := by
  unfold parseArraySourceInv
  exact (composedAux_cell_content (id := id) (m0 := m0) hA hPF hPC
    (2 * (s.n - s.i + 1))).2.1 depth s hframe

theorem parseObjectSourceInv_cell_content_of_ops {S : Singletons}
    {H : ParserInvOps S} {id : AllocId} {m0 : Mem}
    (hA : H.A.Admissible) (hPF : SourceParserOpsFrame S H id)
    (hPC : SourceParserOpsCellContent S H id)
    (depth : Nat) {s : ParserState} (hframe : M1CellFrame id m0 s) :
    ScanOutcomeCellFrame id m0 (parseObjectSourceInv H depth s) := by
  unfold parseObjectSourceInv
  exact (composedAux_cell_content (id := id) (m0 := m0) hA hPF hPC
    (2 * (s.n - s.i + 1))).2.2.2.1 depth s hframe

theorem parserRunSourceInv_cell_content
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s)
    {id : AllocId} (hprot : M1ProtectedCell id s.mem s.snk)
    {r : ScanOutcome ParserState}
    (h : parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s = r) :
    r.state.mem.cells id = s.mem.cells id := by
  have hframe : M1CellFrame id s.mem s := ⟨⟨hinv.dom.wf, hprot⟩, rfl⟩
  have hc := scanOutcomeCellContent_state (scanOutcomeCellFrame_cells
    (parserRunSourceInv_cellFrame (S := S) (A := A) (E := E) hA hL hU
      (id := id) (m0 := s.mem) hframe))
  simpa [h] using hc

theorem parseValueHereSourceInv_cell_content
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) (depth : Nat)
    {s : ParserState} (hinv : ParserInv S s)
    {id : AllocId} (hprot : M1ProtectedCell id s.mem s.snk)
    {r : ScanOutcome ParserState}
    (h : parseValueHereSourceInv (sourceFullInvOps S A E hA hL hU) depth s = r) :
    r.state.mem.cells id = s.mem.cells id := by
  have hframe : M1CellFrame id s.mem s := ⟨⟨hinv.dom.wf, hprot⟩, rfl⟩
  have hPF : SourceParserOpsFrame S (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_frame (S := S) (A := A) (E := E) hA hL hU (id := id)
  have hPC : SourceParserOpsCellContent S
      (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_cellContent (S := S) (A := A) (E := E) hA hL hU
      (id := id)
  have hc := scanOutcomeCellContent_state (scanOutcomeCellFrame_cells
    (parseValueHereSourceInv_cell_content_of_ops (S := S) (id := id)
      (m0 := s.mem) hA hPF hPC depth hframe))
  simpa [h] using hc

theorem parseArraySourceInv_cell_content
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) (depth : Nat)
    {s : ParserState} (hinv : ParserInv S s)
    {id : AllocId} (hprot : M1ProtectedCell id s.mem s.snk)
    {r : ScanOutcome ParserState}
    (h : parseArraySourceInv (sourceFullInvOps S A E hA hL hU) depth s = r) :
    r.state.mem.cells id = s.mem.cells id := by
  have hframe : M1CellFrame id s.mem s := ⟨⟨hinv.dom.wf, hprot⟩, rfl⟩
  have hPF : SourceParserOpsFrame S (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_frame (S := S) (A := A) (E := E) hA hL hU (id := id)
  have hPC : SourceParserOpsCellContent S
      (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_cellContent (S := S) (A := A) (E := E) hA hL hU
      (id := id)
  have hc := scanOutcomeCellContent_state (scanOutcomeCellFrame_cells
    (parseArraySourceInv_cell_content_of_ops (S := S) (id := id)
      (m0 := s.mem) hA hPF hPC depth hframe))
  simpa [h] using hc

theorem parseObjectSourceInv_cell_content
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions) (depth : Nat)
    {s : ParserState} (hinv : ParserInv S s)
    {id : AllocId} (hprot : M1ProtectedCell id s.mem s.snk)
    {r : ScanOutcome ParserState}
    (h : parseObjectSourceInv (sourceFullInvOps S A E hA hL hU) depth s = r) :
    r.state.mem.cells id = s.mem.cells id := by
  have hframe : M1CellFrame id s.mem s := ⟨⟨hinv.dom.wf, hprot⟩, rfl⟩
  have hPF : SourceParserOpsFrame S (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_frame (S := S) (A := A) (E := E) hA hL hU (id := id)
  have hPC : SourceParserOpsCellContent S
      (sourceFullInvOps S A E hA hL hU) id :=
    sourceFullInvOps_cellContent (S := S) (A := A) (E := E) hA hL hU
      (id := id)
  have hc := scanOutcomeCellContent_state (scanOutcomeCellFrame_cells
    (parseObjectSourceInv_cell_content_of_ops (S := S) (id := id)
      (m0 := s.mem) hA hPF hPC depth hframe))
  simpa [h] using hc

/-- C19 function/cell form: content readbacks for a protected cell through
any outcome of `parserRunSourceInv` over `sourceFullInvOps`. -/
theorem parserRunSourceInv_cell_content_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s)
    {id : AllocId} {c : Cell} (hcell : s.mem.cells id = some c)
    (hprot : M1ProtectedCell id s.mem s.snk)
    {r : ScanOutcome ParserState}
    (h : parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s = r) :
    r.state.mem.cells id = some c := by
  have hc := parserRunSourceInv_cell_content (S := S) (A := A) (E := E)
    hA hL hU hinv hprot h
  rw [hc, hcell]

theorem parserRunSourceInv_cell_eq
    {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    (hU : E.layout.unicode.Assumptions)
    {s : ParserState} (hinv : ParserInv S s)
    {id : AllocId} {c : Cell} (hcell : s.mem.cells id = some c)
    (hprot : M1ProtectedCell id s.mem s.snk) :
    (parserRunSourceInv (sourceFullInvOps S A E hA hL hU) s).state.mem.cells
        id = some c :=
  parserRunSourceInv_cell_content_eq (S := S) (A := A) (E := E)
    hA hL hU hinv hcell hprot rfl

end Zjson.ParserProof.FusedRefinement
