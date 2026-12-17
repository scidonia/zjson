/-
Site construction and the derived T3 memory preconditions.

Each faithful T8 site record is *constructed* from the model, with
`mem := World.mem W` and `arg := ...Arg W.env`; its memory precondition is
derived from `WorldWF`, never assumed.  The decoded instances (line 366 and
line 391's else branch) are not representable by T8's `BodyScanSite`,
whose `nEq` is the source-span relation, so this module owns `Scan366Site` and
`Scan391Site` carrying the actual `n` equations.  The `*SiteOf_identity` lemmas
are `rfl`-closed definitional projections; the non-vacuous content is the
derived precondition here and the model pre/outcome theorems in the next
modules.
-/
import Zjson.ParserProof.SourceModel.Layout
import Zjson.ParserProof.Consume.Defs
import Zjson.ParserProof.Consume.Sites
import Zjson.ParserProof.Core.Phases

namespace Zjson.ParserProof.SourceModel

open Zjson.Core
open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.ParserProof.Consume

/-! ## Private helpers -/

/-- A region starting at a buffer's allocation start and no longer than its
minimum length is inside that allocation. -/
private theorem ext_within {W : World} (h : WorldWF W) {b : Buf} {len : Nat}
    (hlen : len ≤ Buf.minLen W b) :
    Region.within (W.ext b) ⟨(W.ext b).start, len⟩ := by
  refine within_of_minLen h (Nat.le_refl _) ?_
  show (W.ext b).start + len ≤ (W.ext b).start + Buf.minLen W b
  omega
#print axioms ext_within

private theorem readable_ext {W : World} (h : WorldWF W) {b : Buf} {len : Nat}
    (hlen : len ≤ Buf.minLen W b) :
    (World.mem W).readable ⟨(W.ext b).start, len⟩ :=
  readable_of_within (ext_within h hlen)
#print axioms readable_ext

private theorem writable_ext {W : World} (h : WorldWF W) {b : Buf}
    (hb : Buf.writable b = true) {len : Nat} (hlen : len ≤ Buf.minLen W b) :
    (World.mem W).writable ⟨(W.ext b).start, len⟩ :=
  writable_of_within hb (ext_within h hlen)
#print axioms writable_ext

private theorem sep_disjoint {W : World} (h : WorldWF W) (p : SepPair)
    {r s : Region} (hr : Region.within (SepPair.regions W p).1 r)
    (hs : Region.within (SepPair.regions W p).2 s) : Region.disjoint r s :=
  disjoint_of_within (h.sep p) hr hs
#print axioms sep_disjoint

/-! ## `llzig_validate_body` -/

theorem validateBodyMemPre_of_world (W : World) (h : WorldWF W) :
    ValidateBodyMemPre (World.mem W) (validateBodyArg W.env) := by
  have hwinClose : Region.within (W.ext .win) ⟨(W.ext .win).start, W.close⟩ :=
    ext_within h (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
  have hxpFull : Region.within (W.ext .xp) ⟨(W.ext .xp).start, 4 * W.nxp⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hwinRead : (World.mem W).readable ⟨(W.ext .win).start, W.close⟩ :=
    readable_of_within hwinClose
  have hxpRead : (World.mem W).readable ⟨(W.ext .xp).start, 4 * W.nxp⟩ :=
    readable_of_within hxpFull
  have hxpAligned : Region.aligned ⟨(W.ext .xp).start, 4 * W.nxp⟩ 4 :=
    aligned_of_dvd (h.startAligned .xp) ⟨W.nxp, rfl⟩
  have hxjBound : (World.mem W).word64 (W.ext .xjCell).start ≤ W.nxp := by
    rw [h.xjWord]; exact h.xjBound
  have hcursor : ValidateBodyCursorInvariant (World.mem W) (validateBodyArg W.env) := by
    intro k hk hkn
    have hk' : W.xjValue ≤ k := by rw [← h.xjWord]; exact hk
    exact h.escapeCursor k hk' hkn
  have hxjR : (World.mem W).readable ⟨(W.ext .xjCell).start, 8⟩ :=
    readable_ext h (by simp [Buf.minLen])
  have hxjW : (World.mem W).writable ⟨(W.ext .xjCell).start, 8⟩ :=
    writable_ext h (by decide) (by simp [Buf.minLen])
  have hreasonW : (World.mem W).writable ⟨(W.ext .reasonCell).start, 4⟩ :=
    writable_ext h (by decide) (by simp [Buf.minLen])
  have hoffW : (World.mem W).writable ⟨(W.ext .offCell).start, 8⟩ :=
    writable_ext h (by decide) (by simp [Buf.minLen])
  have hxjA : Region.aligned ⟨(W.ext .xjCell).start, 8⟩ 8 :=
    aligned_of_dvd (h.startAligned .xjCell) ⟨1, rfl⟩
  have hreasonA : Region.aligned ⟨(W.ext .reasonCell).start, 4⟩ 4 :=
    aligned_of_dvd (h.startAligned .reasonCell) ⟨1, rfl⟩
  have hoffA : Region.aligned ⟨(W.ext .offCell).start, 8⟩ 8 :=
    aligned_of_dvd (h.startAligned .offCell) ⟨1, rfl⟩
  have hxj8 : Region.within (W.ext .xjCell) ⟨(W.ext .xjCell).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hreason4 : Region.within (W.ext .reasonCell) ⟨(W.ext .reasonCell).start, 4⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hoff8 : Region.within (W.ext .offCell) ⟨(W.ext .offCell).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  refine ⟨hwinRead, hxpRead, hxpAligned, h.escapeSorted, hxjBound, hcursor, hxjR,
    hxjW, hreasonW, hoffW, hxjA, hreasonA, hoffA, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact sep_disjoint h .xjReason hxj8 hreason4
      · exact sep_disjoint h .xjOff hxj8 hoff8
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .reasonOff hreason4 hoff8
    · intro s hs; simp at hs
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact sep_disjoint h .xjWin hxj8 hwinClose
    · exact sep_disjoint h .xjXp hxj8 hxpFull
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact sep_disjoint h .reasonWin hreason4 hwinClose
    · exact sep_disjoint h .reasonXp hreason4 hxpFull
    · exact sep_disjoint h .reasonXj hreason4 hxj8
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact sep_disjoint h .offWin hoff8 hwinClose
    · exact sep_disjoint h .offXp hoff8 hxpFull
    · exact sep_disjoint h .offXj hoff8 hxj8
#print axioms validateBodyMemPre_of_world

/-! ## `llzig_body_scan` at line 319 -/

theorem bodyScan319MemPre_of_world (W : World) (h : WorldWF W) :
    BodyScanMemPre (World.mem W) (bodyScan319Arg W.env) := by
  have hread : Region.within (W.ext .win)
      ⟨(W.ext .win).start + W.quote + 1, W.close - W.quote - 1⟩ :=
    within_of_minLen h
      (by show (W.ext .win).start ≤ (W.ext .win).start + W.quote + 1; omega)
      (by
        show (W.ext .win).start + W.quote + 1 + (W.close - W.quote - 1) ≤
          (W.ext .win).start + Buf.minLen W .win
        have hq := h.quoteLtClose; have hcl := h.closeLeN
        simp only [Buf.minLen]
        omega)
  have hnc : Region.within (W.ext .at319) ⟨(W.ext .at319).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hsur : Region.within (W.ext .sur319) ⟨(W.ext .sur319).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  refine ⟨readable_of_within hread,
    writable_ext h (by decide) (by simp [Buf.minLen]),
    writable_ext h (by decide) (by simp [Buf.minLen]),
    aligned_of_dvd (h.startAligned .at319) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .sur319) ⟨1, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .at319Sur (ext_within h (by simp [Buf.minLen])) hsur
    · intro s hs; simp at hs
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact sep_disjoint h .at319Win hnc hread
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact sep_disjoint h .sur319Win hsur hread
#print axioms bodyScan319MemPre_of_world

/-! ## `llzig_body_scan` at line 366 -/

theorem bodyScan366MemPre_of_world (W : World) (h : WorldWF W) :
    BodyScanMemPre (World.mem W) (bodyScan366Arg W.env) := by
  have hread : Region.within (W.ext .scratch)
      ⟨(W.ext .scratch).start, W.outnValue⟩ :=
    ext_within h (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
  have hnc : Region.within (W.ext .nc366) ⟨(W.ext .nc366).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hsur : Region.within (W.ext .sur366) ⟨(W.ext .sur366).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  refine ⟨readable_of_within hread,
    writable_ext h (by decide) (by simp [Buf.minLen]),
    writable_ext h (by decide) (by simp [Buf.minLen]),
    aligned_of_dvd (h.startAligned .nc366) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .sur366) ⟨1, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .nc366Sur hnc hsur
    · intro s hs; simp at hs
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact sep_disjoint h .nc366Scratch hnc hread
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl
    exact sep_disjoint h .sur366Scratch hsur hread
#print axioms bodyScan366MemPre_of_world

/-! ## `llzig_body_scan` at line 391 -/

theorem bodyScan391MemPre_of_world (W : World) (h : WorldWF W) :
    BodyScanMemPre (World.mem W) (bodyScan391Arg W.env) := by
  have hreadWin : Region.within (W.ext .win)
      ⟨(W.ext .win).start + W.quote + 1, W.close - W.quote - 1⟩ := by
    refine within_of_minLen h
      (by show (W.ext .win).start ≤ (W.ext .win).start + W.quote + 1; omega) ?_
    show (W.ext .win).start + W.quote + 1 + (W.close - W.quote - 1) ≤
      (W.ext .win).start + Buf.minLen W .win
    have hq := h.quoteLtClose; have hcl := h.closeLeN
    simp only [Buf.minLen]
    omega
  have hreadScratch : Region.within (W.ext .scratch)
      ⟨(W.ext .scratch).start, W.outnValue⟩ :=
    ext_within h (by
      have hq := h.quoteLtClose; have ho := h.outnLeBody
      simp only [Buf.minLen]
      omega)
  have hnc : Region.within (W.ext .at391) ⟨(W.ext .at391).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hsur : Region.within (W.ext .sur391) ⟨(W.ext .sur391).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  by_cases hf : W.form = 1
  · have hd : decide (W.form = 1) = true := by simp [hf]
    have e1 : bodyScan391Arg W.env =
        { p := (W.ext .win).start + W.quote + 1, n := W.close - W.quote - 1,
          nc := (W.ext .at391).start, sur := (W.ext .sur391).start } := by
      show (bodyScan391Exprs (decide (W.form = 1))).toArgs W.env = _
      rw [hd]
      rfl
    rw [e1]
    refine ⟨readable_of_within hreadWin,
      writable_ext h (by decide) (by simp [Buf.minLen]),
      writable_ext h (by decide) (by simp [Buf.minLen]),
      aligned_of_dvd (h.startAligned .at391) ⟨1, rfl⟩,
      aligned_of_dvd (h.startAligned .sur391) ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, trivial⟩
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        exact sep_disjoint h .at391Sur hnc hsur
      · intro s hs; simp at hs
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .at391Win hnc hreadWin
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .sur391Win hsur hreadWin
  · have hd : decide (W.form = 1) = false := by simp [hf]
    have e2 : bodyScan391Arg W.env =
        { p := (W.ext .scratch).start, n := W.outnValue,
          nc := (W.ext .at391).start, sur := (W.ext .sur391).start } := by
      show (bodyScan391Exprs (decide (W.form = 1))).toArgs W.env = _
      rw [hd]
      rfl
    rw [e2]
    refine ⟨readable_of_within hreadScratch,
      writable_ext h (by decide) (by simp [Buf.minLen]),
      writable_ext h (by decide) (by simp [Buf.minLen]),
      aligned_of_dvd (h.startAligned .at391) ⟨1, rfl⟩,
      aligned_of_dvd (h.startAligned .sur391) ⟨1, rfl⟩, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, trivial⟩
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl
        exact sep_disjoint h .at391Sur hnc hsur
      · intro s hs; simp at hs
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .at391Scratch hnc hreadScratch
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .sur391Scratch hsur hreadScratch
#print axioms bodyScan391MemPre_of_world

/-! ## `llzig_string_body` -/

theorem stringBodyMemPre_of_world (W : World) (h : WorldWF W) :
    StringBodyMemPre (World.mem W) (stringBodyArg W.env) := by
  have hwin : Region.within (W.ext .win) ⟨(W.ext .win).start, W.n + 31⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hscratch : Region.within (W.ext .scratch)
      ⟨(W.ext .scratch).start, W.close - W.quote - 1 + 64⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hxp : Region.within (W.ext .xp) ⟨(W.ext .xp).start, 4 * W.nxp⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hxj8 : Region.within (W.ext .xjCell) ⟨(W.ext .xjCell).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  have houtn8 : Region.within (W.ext .outnCell) ⟨(W.ext .outnCell).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  have herrOff8 : Region.within (W.ext .errOffCell) ⟨(W.ext .errOffCell).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hcursor : StringBodyCursorInvariant (World.mem W) (stringBodyArg W.env) := by
    intro k hk hkn
    have hk' : W.xjValue ≤ k := by rw [← h.xjWord]; exact hk
    exact h.escapeCursor k hk' hkn
  refine ⟨readable_of_within hwin,
    writable_ext h (by decide) (Nat.le_refl _),
    readable_of_within hxp,
    aligned_of_dvd (h.startAligned .xp) ⟨W.nxp, rfl⟩,
    h.escapeSorted,
    (by show (World.mem W).word64 (W.ext .xjCell).start ≤ W.nxp
        rw [h.xjWord]; exact h.xjBound),
    hcursor,
    (by
      show W.quote + 1 + (W.close - W.quote - 1) ≤ 2 ^ 32
      have hq := h.quoteLtClose; have hu := h.u32Close
      omega),
    writable_ext h (by decide) (by simp [Buf.minLen]),
    writable_ext h (by decide) (by simp [Buf.minLen]),
    readable_of_within hxj8,
    writable_ext h (by decide) (by simp [Buf.minLen]),
    aligned_of_dvd (h.startAligned .outnCell) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .xjCell) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .errOffCell) ⟨1, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sep_disjoint h .scratchWin hscratch hwin
  · exact sep_disjoint h .scratchXp hscratch hxp
  · refine ⟨?_, ?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact sep_disjoint h .outnXj houtn8 hxj8
      · exact sep_disjoint h .outnErrOff houtn8 herrOff8
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .xjErrOff hxj8 herrOff8
    · intro s hs; simp at hs
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact sep_disjoint h .outnScratch houtn8 hscratch
    · exact sep_disjoint h .outnWin houtn8 hwin
    · exact sep_disjoint h .outnXp houtn8 hxp
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact sep_disjoint h .xjScratch hxj8 hscratch
    · exact sep_disjoint h .xjWin hxj8 hwin
    · exact sep_disjoint h .xjXp hxj8 hxp
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact sep_disjoint h .errOffScratch herrOff8 hscratch
    · exact sep_disjoint h .errOffWin herrOff8 hwin
    · exact sep_disjoint h .errOffXp herrOff8 hxp
#print axioms stringBodyMemPre_of_world

/-! ## `llzig_source_offset` -/

theorem sourceOffsetMemPre_of_world (W : World) (h : WorldWF W) :
    SourceOffsetMemPre (World.mem W) (sourceOffsetArg W.env) := by
  have hwinClose : Region.within (W.ext .win) ⟨(W.ext .win).start, W.close⟩ :=
    ext_within h (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
  exact ⟨readable_of_within hwinClose, h.sourceOfInBody⟩
#print axioms sourceOffsetMemPre_of_world

/-! ## `llzig_gap_recover` -/

theorem gapRecoverEntryPre_of_world (W : World) (h : WorldWF W)
    (hasErr errOff : Buf) :
    GapRecoverEntryPre (World.mem W) (gapRecoverArg W.env hasErr errOff) :=
  h.epEntry
#print axioms gapRecoverEntryPre_of_world

theorem gapRecover707MemPre_of_world (W : World) (h : WorldWF W) :
    GapRecoverMemPre (World.mem W) (gapRecover707Arg W.env) := by
  have hb : (World.mem W).readable ⟨W.bBase, W.n⟩ := by
    rcases h.bIsDocOrWin with hd | hw
    · rw [hd]; exact readable_ext h (b := .doc) (by simp [Buf.minLen])
    · rw [hw]; exact readable_ext h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
  have hix : Region.within (W.ext .ep) ⟨(W.ext .ep).start, 4 * W.ixLen⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hhasErr : Region.within (W.ext .hasErr707) ⟨(W.ext .hasErr707).start, 4⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hgapOff : Region.within (W.ext .gapOff707) ⟨(W.ext .gapOff707).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  refine ⟨hb, readable_of_within hix,
    writable_ext h (by decide) (by simp [Buf.minLen]),
    writable_ext h (by decide) (by simp [Buf.minLen]),
    aligned_of_dvd (h.startAligned .hasErr707) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .gapOff707) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .ep) ⟨W.ixLen, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .hasErr707GapOff hhasErr hgapOff
    · intro s hs; simp at hs
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases h.bIsDocOrWin with hd | hw
      · have hbw : Region.within (W.ext .doc) ⟨W.bBase, W.n⟩ := by
          rw [hd]; exact ext_within h (b := .doc) (by simp [Buf.minLen])
        exact sep_disjoint h .hasErr707Doc hhasErr hbw
      · have hbw : Region.within (W.ext .win) ⟨W.bBase, W.n⟩ := by
          rw [hw]; exact ext_within h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
        exact sep_disjoint h .hasErr707Win hhasErr hbw
    · exact sep_disjoint h .hasErr707Ep hhasErr hix
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases h.bIsDocOrWin with hd | hw
      · have hbw : Region.within (W.ext .doc) ⟨W.bBase, W.n⟩ := by
          rw [hd]; exact ext_within h (b := .doc) (by simp [Buf.minLen])
        exact sep_disjoint h .gapOff707Doc hgapOff hbw
      · have hbw : Region.within (W.ext .win) ⟨W.bBase, W.n⟩ := by
          rw [hw]; exact ext_within h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
        exact sep_disjoint h .gapOff707Win hgapOff hbw
    · exact sep_disjoint h .gapOff707Ep hgapOff hix
#print axioms gapRecover707MemPre_of_world

theorem gapRecover735MemPre_of_world (W : World) (h : WorldWF W) :
    GapRecoverMemPre (World.mem W) (gapRecover735Arg W.env) := by
  have hb : (World.mem W).readable ⟨W.bBase, W.n⟩ := by
    rcases h.bIsDocOrWin with hd | hw
    · rw [hd]; exact readable_ext h (b := .doc) (by simp [Buf.minLen])
    · rw [hw]; exact readable_ext h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
  have hix : Region.within (W.ext .ep) ⟨(W.ext .ep).start, 4 * W.ixLen⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hhasErr : Region.within (W.ext .hasErr735) ⟨(W.ext .hasErr735).start, 4⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hgapOff : Region.within (W.ext .gapOff735) ⟨(W.ext .gapOff735).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  refine ⟨hb, readable_of_within hix,
    writable_ext h (by decide) (by simp [Buf.minLen]),
    writable_ext h (by decide) (by simp [Buf.minLen]),
    aligned_of_dvd (h.startAligned .hasErr735) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .gapOff735) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .ep) ⟨W.ixLen, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .hasErr735GapOff hhasErr hgapOff
    · intro s hs; simp at hs
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases h.bIsDocOrWin with hd | hw
      · have hbw : Region.within (W.ext .doc) ⟨W.bBase, W.n⟩ := by
          rw [hd]; exact ext_within h (b := .doc) (by simp [Buf.minLen])
        exact sep_disjoint h .hasErr735Doc hhasErr hbw
      · have hbw : Region.within (W.ext .win) ⟨W.bBase, W.n⟩ := by
          rw [hw]; exact ext_within h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
        exact sep_disjoint h .hasErr735Win hhasErr hbw
    · exact sep_disjoint h .hasErr735Ep hhasErr hix
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases h.bIsDocOrWin with hd | hw
      · have hbw : Region.within (W.ext .doc) ⟨W.bBase, W.n⟩ := by
          rw [hd]; exact ext_within h (b := .doc) (by simp [Buf.minLen])
        exact sep_disjoint h .gapOff735Doc hgapOff hbw
      · have hbw : Region.within (W.ext .win) ⟨W.bBase, W.n⟩ := by
          rw [hw]; exact ext_within h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
        exact sep_disjoint h .gapOff735Win hgapOff hbw
    · exact sep_disjoint h .gapOff735Ep hgapOff hix
#print axioms gapRecover735MemPre_of_world

theorem gapRecover744MemPre_of_world (W : World) (h : WorldWF W) :
    GapRecoverMemPre (World.mem W) (gapRecover744Arg W.env) := by
  have hb : (World.mem W).readable ⟨W.bBase, W.n⟩ := by
    rcases h.bIsDocOrWin with hd | hw
    · rw [hd]; exact readable_ext h (b := .doc) (by simp [Buf.minLen])
    · rw [hw]; exact readable_ext h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
  have hix : Region.within (W.ext .ep) ⟨(W.ext .ep).start, 4 * W.ixLen⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hhasErr : Region.within (W.ext .hasErr744) ⟨(W.ext .hasErr744).start, 4⟩ :=
    ext_within h (by simp [Buf.minLen])
  have hgapOff : Region.within (W.ext .gapOff744) ⟨(W.ext .gapOff744).start, 8⟩ :=
    ext_within h (by simp [Buf.minLen])
  refine ⟨hb, readable_of_within hix,
    writable_ext h (by decide) (by simp [Buf.minLen]),
    writable_ext h (by decide) (by simp [Buf.minLen]),
    aligned_of_dvd (h.startAligned .hasErr744) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .gapOff744) ⟨1, rfl⟩,
    aligned_of_dvd (h.startAligned .ep) ⟨W.ixLen, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, trivial⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl
      exact sep_disjoint h .hasErr744GapOff hhasErr hgapOff
    · intro s hs; simp at hs
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases h.bIsDocOrWin with hd | hw
      · have hbw : Region.within (W.ext .doc) ⟨W.bBase, W.n⟩ := by
          rw [hd]; exact ext_within h (b := .doc) (by simp [Buf.minLen])
        exact sep_disjoint h .hasErr744Doc hhasErr hbw
      · have hbw : Region.within (W.ext .win) ⟨W.bBase, W.n⟩ := by
          rw [hw]; exact ext_within h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
        exact sep_disjoint h .hasErr744Win hhasErr hbw
    · exact sep_disjoint h .hasErr744Ep hhasErr hix
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases h.bIsDocOrWin with hd | hw
      · have hbw : Region.within (W.ext .doc) ⟨W.bBase, W.n⟩ := by
          rw [hd]; exact ext_within h (b := .doc) (by simp [Buf.minLen])
        exact sep_disjoint h .gapOff744Doc hgapOff hbw
      · have hbw : Region.within (W.ext .win) ⟨W.bBase, W.n⟩ := by
          rw [hw]; exact ext_within h (b := .win) (by have hq := h.quoteLtClose; have hcl := h.closeLeN; have ho := h.outnLeBody; simp only [Buf.minLen]; omega)
        exact sep_disjoint h .gapOff744Win hgapOff hbw
    · exact sep_disjoint h .gapOff744Ep hgapOff hix
#print axioms gapRecover744MemPre_of_world

theorem gapRecover_kLtNix {i : ScalarInput} {W : World}
    (hrep : ScalarWorldRep i W) (h : WorldWF W)
    (hk : i.k < i.base.ep.length) : i.k < 18446744073709551615 := by
  have hk' : i.k < W.ixLen := by rw [hrep.ixLen]; exact hk
  exact lt_u64max_of_lt_ixLen h hk'
#print axioms gapRecover_kLtNix

/-! ## The decoded scan records -/

/-- The line 366 `llzig_body_scan` instance: it scans the decoded `outn` bytes,
not the source span. -/
structure Scan366Site (i : BodyInput) where
  mem : Mem
  arg : BodyScanArgs
  outn : Nat
  nEq : arg.n = outn
  call : CallSite
  callMem : call ∈ callSites
  callCaller : call.caller = "walkBody"
  callCallee : call.callee = "llzig_body_scan"
  line : Nat
  lineEq : call.line = line
  memPre : BodyScanMemPre mem arg

/-- The line 391 `llzig_body_scan` instance: the `form == 1` branch scans the
source span `bodyp`/`len`, the else branch the decoded `c.scratch`/`outn`. -/
structure Scan391Site (i : BodyInput) where
  mem : Mem
  arg : BodyScanArgs
  outn : Nat
  form : Nat
  nEq : arg.n = if form = 1 then i.close - i.quote - 1 else outn
  call : CallSite
  callMem : call ∈ callSites
  callCaller : call.caller = "walkBody"
  callCallee : call.callee = "llzig_body_scan"
  line : Nat
  lineEq : call.line = line
  memPre : BodyScanMemPre mem arg

/-! ## Site construction -/

def validateBodySiteOf (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) : ValidateBodySite i :=
  { mem := World.mem W
    arg := validateBodyArg W.env
    quoteEq := hrep.quote
    closeEq := hrep.close
    call := ⟨308, "walkBody", "llzig_validate_body"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    callLine := rfl
    memPre := validateBodyMemPre_of_world W h }

def bodyScan319SiteOf (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) : BodyScanSite i :=
  { mem := World.mem W
    arg := bodyScan319Arg W.env
    nEq := by
      show W.close - W.quote - 1 = i.close - i.quote - 1
      rw [hrep.close, hrep.quote]
    call := ⟨319, "walkBody", "llzig_body_scan"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 319
    lineEq := rfl
    memPre := bodyScan319MemPre_of_world W h }

def bodyScan366SiteOf (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) : Scan366Site i :=
  { mem := World.mem W
    arg := bodyScan366Arg W.env
    outn := W.outnValue
    nEq := rfl
    call := ⟨366, "walkBody", "llzig_body_scan"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 366
    lineEq := rfl
    memPre := bodyScan366MemPre_of_world W h }

def bodyScan391SiteOf (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) : Scan391Site i :=
  { mem := World.mem W
    arg := bodyScan391Arg W.env
    outn := W.outnValue
    form := W.form
    nEq := by
      by_cases hf : W.form = 1
      · have hd : decide (W.form = 1) = true := by simp [hf]
        simp [bodyScan391Arg, hd, bodyScan391Exprs, BodyScanExprs.toArgs,
          Expr.eval, Env.get, World.env, hf, hrep.close, hrep.quote]
      · have hd : decide (W.form = 1) = false := by simp [hf]
        simp [bodyScan391Arg, hd, bodyScan391Exprs, BodyScanExprs.toArgs,
          Expr.eval, Env.get, World.env, hf]
    call := ⟨391, "walkBody", "llzig_body_scan"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 391
    lineEq := rfl
    memPre := bodyScan391MemPre_of_world W h }

def stringBodySiteOf (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) : StringBodySite i :=
  { mem := World.mem W
    arg := stringBodyArg W.env
    quoteEq := hrep.quote
    closeEq := hrep.close
    nEq := hrep.n
    geom := ⟨rfl, rfl⟩
    call := ⟨347, "walkBody", "llzig_string_body"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    callLine := rfl
    memPre := stringBodyMemPre_of_world W h }

def sourceOffsetSiteOf (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) : SourceOffsetSite i :=
  { mem := World.mem W
    arg := sourceOffsetArg W.env
    quoteEq := hrep.quote
    closeEq := hrep.close
    nEq := hrep.n
    call := ⟨373, "walkBody", "llzig_source_offset"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    callLine := rfl
    memPre := sourceOffsetMemPre_of_world W h }

def gapRecover707SiteOf (W : World) (i : ScalarInput)
    (hrep : ScalarWorldRep i W) (h : WorldWF W) (hk : i.k < i.base.ep.length) :
    GapRecoverSite i :=
  { mem := World.mem W
    arg := gapRecover707Arg W.env
    posEq := hrep.p
    nEq := hrep.n
    kEq := hrep.k
    ixLenEq := hrep.ixLen
    kLtNix := gapRecover_kLtNix hrep h hk
    entryPre := gapRecoverEntryPre_of_world W h .hasErr707 .gapOff707
    call := ⟨707, "scalarAt", "llzig_gap_recover"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 707
    lineEq := rfl
    memPre := gapRecover707MemPre_of_world W h }

def gapRecover735SiteOf (W : World) (i : ScalarInput)
    (hrep : ScalarWorldRep i W) (h : WorldWF W) (hk : i.k < i.base.ep.length) :
    GapRecoverSite i :=
  { mem := World.mem W
    arg := gapRecover735Arg W.env
    posEq := hrep.p
    nEq := hrep.n
    kEq := hrep.k
    ixLenEq := hrep.ixLen
    kLtNix := gapRecover_kLtNix hrep h hk
    entryPre := gapRecoverEntryPre_of_world W h .hasErr735 .gapOff735
    call := ⟨735, "scalarAt", "llzig_gap_recover"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 735
    lineEq := rfl
    memPre := gapRecover735MemPre_of_world W h }

def gapRecover744SiteOf (W : World) (i : ScalarInput)
    (hrep : ScalarWorldRep i W) (h : WorldWF W) (hk : i.k < i.base.ep.length) :
    GapRecoverSite i :=
  { mem := World.mem W
    arg := gapRecover744Arg W.env
    posEq := hrep.p
    nEq := hrep.n
    kEq := hrep.k
    ixLenEq := hrep.ixLen
    kLtNix := gapRecover_kLtNix hrep h hk
    entryPre := gapRecoverEntryPre_of_world W h .hasErr744 .gapOff744
    call := ⟨744, "scalarAt", "llzig_gap_recover"⟩
    callMem := by decide
    callCaller := rfl
    callCallee := rfl
    line := 744
    lineEq := rfl
    memPre := gapRecover744MemPre_of_world W h }

/-! ## Identities (definitional projections) -/

theorem validateBodySiteOf_identity (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) :
    (validateBodySiteOf W i hrep h).mem = World.mem W ∧
    (validateBodySiteOf W i hrep h).arg = validateBodyExprs.toArgs W.env := ⟨rfl, rfl⟩
#print axioms validateBodySiteOf_identity

theorem bodyScan319SiteOf_identity (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) :
    (bodyScan319SiteOf W i hrep h).mem = World.mem W ∧
    (bodyScan319SiteOf W i hrep h).arg = bodyScan319Exprs.toArgs W.env := ⟨rfl, rfl⟩
#print axioms bodyScan319SiteOf_identity

theorem bodyScan366SiteOf_identity (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) :
    (bodyScan366SiteOf W i hrep h).mem = World.mem W ∧
    (bodyScan366SiteOf W i hrep h).arg = bodyScan366Exprs.toArgs W.env ∧
    (bodyScan366SiteOf W i hrep h).outn = W.outnValue := ⟨rfl, rfl, rfl⟩
#print axioms bodyScan366SiteOf_identity

theorem bodyScan391SiteOf_identity (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) :
    (bodyScan391SiteOf W i hrep h).mem = World.mem W ∧
    (bodyScan391SiteOf W i hrep h).arg =
      (bodyScan391Exprs (decide (W.form = 1))).toArgs W.env ∧
    (bodyScan391SiteOf W i hrep h).outn = W.outnValue ∧
    (bodyScan391SiteOf W i hrep h).form = W.form := ⟨rfl, rfl, rfl, rfl⟩
#print axioms bodyScan391SiteOf_identity

theorem stringBodySiteOf_identity (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) :
    (stringBodySiteOf W i hrep h).mem = World.mem W ∧
    (stringBodySiteOf W i hrep h).arg = stringBodyExprs.toArgs W.env := ⟨rfl, rfl⟩
#print axioms stringBodySiteOf_identity

theorem sourceOffsetSiteOf_identity (W : World) (i : BodyInput)
    (hrep : BodyWorldRep i W) (h : WorldWF W) :
    (sourceOffsetSiteOf W i hrep h).mem = World.mem W ∧
    (sourceOffsetSiteOf W i hrep h).arg = sourceOffsetExprs.toArgs W.env := ⟨rfl, rfl⟩
#print axioms sourceOffsetSiteOf_identity

theorem gapRecover707SiteOf_identity (W : World) (i : ScalarInput)
    (hrep : ScalarWorldRep i W) (h : WorldWF W) (hk : i.k < i.base.ep.length) :
    (gapRecover707SiteOf W i hrep h hk).mem = World.mem W ∧
    (gapRecover707SiteOf W i hrep h hk).arg =
      (gapRecoverExprs .hasErr707 .gapOff707).toArgs W.env := ⟨rfl, rfl⟩
#print axioms gapRecover707SiteOf_identity

theorem gapRecover735SiteOf_identity (W : World) (i : ScalarInput)
    (hrep : ScalarWorldRep i W) (h : WorldWF W) (hk : i.k < i.base.ep.length) :
    (gapRecover735SiteOf W i hrep h hk).mem = World.mem W ∧
    (gapRecover735SiteOf W i hrep h hk).arg =
      (gapRecoverExprs .hasErr735 .gapOff735).toArgs W.env := ⟨rfl, rfl⟩
#print axioms gapRecover735SiteOf_identity

theorem gapRecover744SiteOf_identity (W : World) (i : ScalarInput)
    (hrep : ScalarWorldRep i W) (h : WorldWF W) (hk : i.k < i.base.ep.length) :
    (gapRecover744SiteOf W i hrep h hk).mem = World.mem W ∧
    (gapRecover744SiteOf W i hrep h hk).arg =
      (gapRecoverExprs .hasErr744 .gapOff744).toArgs W.env := ⟨rfl, rfl⟩
#print axioms gapRecover744SiteOf_identity

end Zjson.ParserProof.SourceModel
