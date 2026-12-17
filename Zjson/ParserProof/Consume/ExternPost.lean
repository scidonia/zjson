/-
Caller-visible projections of the five linked externs' recorded
postconditions, and the per-phase assemblies over the call sites.

Each outcome record holds conjuncts of the recorded post, with every field named
for the phase fact it supplies; no clause is dropped, because `Mem.frame` fixes
only the bytes outside the written regions, so the form-1 destination-bytes
clause of `StringBodyPost` is carried in `StringBodyOutcome.empty` alongside the
frame.

The assemblies take one site per recorded call instance. A site carries the
recorded `CallSite` row it is, so an assembly's argument positions are tied to
the table rows; the argument values and the memory at the call are the
`SourceModel` model's; the extern bodies remain trusted
(`ExternalAssumptions`).
-/
import Zjson.ParserProof.Consume.Sites

namespace Zjson.ParserProof.Consume

open Zjson.Core
open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.Semantics.Model
open Zjson.Writer

/-! ## Outcome records -/

/-- The `llzig_string_body` result the phase re-reads: the form, the three
output cells, the per-form obligations including the form-1 destination-bytes
clause, and the frame. -/
structure StringBodyOutcome (m m' : Mem) (a : StringBodyArgs) (o : StringBodyOut) : Prop where
  formBound : o.form ≤ 2
  outnCell : m'.word64 a.outn = o.outn
  errCell : m'.word64 a.errOff = o.errOff
  cursorCell : m'.word64 a.xj = o.xj
  refused : o.form = 0 →
    o.outn = 0 ∧ a.quote + 1 ≤ o.errOff ∧ o.errOff ≤ a.close ∧ o.xj ≤ a.nxp
  empty : o.form = 1 →
    o.outn = a.len ∧ o.errOff = 0 ∧
      (StringBodyCursorInvariant m a → o.xj = m.word64 a.xj) ∧
      (∀ i, (⟨a.dst, a.len + 64⟩ : Region).contains i →
        m'.byte i = m.byte i)
  decoded : o.form = 2 → o.outn ≤ a.len ∧ o.xj ≤ a.nxp ∧ o.errOff = 0
  frame : Mem.frame m m' [⟨a.dst, a.len + 64⟩, ⟨a.outn, 8⟩, ⟨a.xj, 8⟩, ⟨a.errOff, 8⟩]

/-- The `llzig_body_scan` result: the flags word and the two indices with their
per-bit obligations, and the frame. -/
structure BodyScanOutcome (m m' : Mem) (a : BodyScanArgs) (o : BodyScanOut) : Prop where
  flagBound : o.flags ≤ 3
  ncCell : m'.word64 a.nc = o.nc
  surCell : m'.word64 a.sur = o.sur
  noncharacterInBody : o.flags % 2 = 1 → o.nc < a.n
  noncharacterClear : o.flags % 2 = 0 → o.nc = 0
  surrogateEmpty : o.flags % 4 < 2 → o.sur = 18446744073709551615
  surrogateInBody : o.flags % 4 ≥ 2 → o.sur < a.n
  order : o.flags = 3 → o.nc < o.sur
  frame : Mem.frame m m' [⟨a.nc, 8⟩, ⟨a.sur, 8⟩]

/-- The `llzig_source_offset` result: the decoded byte's source index or the
past-the-body offset, and the empty frame. -/
structure SourceOffsetOutcome (m m' : Mem) (a : SourceOffsetArgs)
    (o : SourceOffsetOut) : Prop where
  decoded : a.d < a.decodedLen →
    o.ret = a.sourceOf a.d ∧ a.quote + 1 ≤ o.ret ∧ o.ret < a.close
  past : a.decodedLen ≤ a.d → o.ret = a.quote + 1
  frame : Mem.frame m m' []

/-- The `llzig_validate_body` result: the verdict, the cursor cell, the accept
and refusal obligations, and the frame. -/
structure ValidateBodyOutcome (m m' : Mem) (a : ValidateBodyArgs)
    (o : ValidateBodyOut) : Prop where
  retBound : o.ret = 0 ∨ o.ret = 1
  cursorCell : m'.word64 a.xj = o.xj
  accept : o.ret = 1 →
    m.word64 a.xj ≤ o.xj ∧ o.xj ≤ a.nxp ∧
      m'.word32 a.reason = m.word32 a.reason ∧
      m'.word64 a.off = m.word64 a.off ∧
      (∀ k, m.word64 a.xj ≤ k → k < o.xj →
        m.word32 (a.xp + 4 * k) < a.close) ∧
      (∀ k, m.word64 a.xj ≤ k → k < a.nxp →
        m.word32 (a.xp + 4 * k) < a.close → k < o.xj)
  refuse : o.ret = 0 →
    (o.reason = 6 ∨ o.reason = 8 ∨ o.reason = 9 ∨ o.reason = 16) ∧
      a.quote + 1 ≤ o.off ∧ o.off < a.close ∧
      m.word64 a.xj < o.xj ∧ o.xj ≤ a.nxp ∧
      m'.word32 a.reason = o.reason ∧
      m'.word64 a.off = o.off
  frame : Mem.frame m m' [⟨a.xj, 8⟩, ⟨a.reason, 4⟩, ⟨a.off, 8⟩]

/-- The `llzig_gap_recover` result: the flag, the two output cells, the clean
and refusing obligations, and the frame. -/
structure GapRecoverOutcome (m m' : Mem) (a : GapRecoverArgs)
    (o : GapRecoverOut) : Prop where
  flagBound : o.hasErr ≤ 1
  errCell : m'.word32 a.hasErr = o.hasErr
  offCell : m'.word64 a.errOff = o.errOff
  cleanClears : o.hasErr = 0 → o.errOff = 0
  refuseInSpan : o.hasErr = 1 → a.pos ≤ o.errOff ∧ o.errOff ≤ a.n
  frame : Mem.frame m m' [⟨a.hasErr, 4⟩, ⟨a.errOff, 8⟩]

/-! ## Projections -/

theorem stringBody_outcome_of_post {m m' : Mem} {a : StringBodyArgs} {o : StringBodyOut}
    (h : StringBodyPost m m' a o) : StringBodyOutcome m m' a o := by
  obtain ⟨hform, houtn, herr, hxj, href0, href1, href2, hframe⟩ := h
  exact
    { formBound := hform
      outnCell := houtn
      errCell := herr
      cursorCell := hxj
      refused := href0
      empty := href1
      decoded := href2
      frame := hframe }

theorem bodyScan_outcome_of_post {m m' : Mem} {a : BodyScanArgs} {o : BodyScanOut}
    (h : BodyScanPost m m' a o) : BodyScanOutcome m m' a o := by
  obtain ⟨hflags, hnc, hsur, h1, h2, h3, h4, h5, hframe⟩ := h
  exact
    { flagBound := hflags
      ncCell := hnc
      surCell := hsur
      noncharacterInBody := h1
      noncharacterClear := h2
      surrogateEmpty := h3
      surrogateInBody := h4
      order := h5
      frame := hframe }

theorem sourceOffset_outcome_of_post {m m' : Mem} {a : SourceOffsetArgs}
    {o : SourceOffsetOut} (h : SourceOffsetPost m m' a o) :
    SourceOffsetOutcome m m' a o := by
  obtain ⟨hdec, hpast, hframe⟩ := h
  exact { decoded := hdec, past := hpast, frame := hframe }

theorem validateBody_outcome_of_post {m m' : Mem} {a : ValidateBodyArgs}
    {o : ValidateBodyOut} (h : ValidateBodyPost m m' a o) :
    ValidateBodyOutcome m m' a o := by
  obtain ⟨hret, hcur, hacc, href, hframe⟩ := h
  exact
    { retBound := hret
      cursorCell := hcur
      accept := hacc
      refuse := href
      frame := hframe }

theorem gapRecover_outcome_of_post {m m' : Mem} {a : GapRecoverArgs}
    {o : GapRecoverOut} (h : GapRecoverPost m m' a o) :
    GapRecoverOutcome m m' a o := by
  obtain ⟨hflag, herr, hoff, hclean, href, hframe⟩ := h
  exact
    { flagBound := hflag
      errCell := herr
      offCell := hoff
      cleanClears := hclean
      refuseInSpan := href
      frame := hframe }

/-! ## Consumption from the caller's assumption bundle -/

theorem stringBody_consume (hA : ExternalAssumptions) {m : Mem} {a : StringBodyArgs}
    (hpre : StringBodyPre m a) : ∃ m' o, StringBodyOutcome m m' a o := by
  obtain ⟨m', o, hpost⟩ := hA.stringBody m a hpre
  exact ⟨m', o, stringBody_outcome_of_post hpost⟩

theorem bodyScan_consume (hA : ExternalAssumptions) {m : Mem} {a : BodyScanArgs}
    (hpre : BodyScanPre m a) : ∃ m' o, BodyScanOutcome m m' a o := by
  obtain ⟨m', o, hpost⟩ := hA.bodyScan m a hpre
  exact ⟨m', o, bodyScan_outcome_of_post hpost⟩

theorem sourceOffset_consume (hA : ExternalAssumptions) {m : Mem} {a : SourceOffsetArgs}
    (hpre : SourceOffsetPre m a) : ∃ m' o, SourceOffsetOutcome m m' a o := by
  obtain ⟨m', o, hpost⟩ := hA.sourceOffset m a hpre
  exact ⟨m', o, sourceOffset_outcome_of_post hpost⟩

theorem validateBody_consume (hA : ExternalAssumptions) {m : Mem} {a : ValidateBodyArgs}
    (hpre : ValidateBodyPre m a) : ∃ m' o, ValidateBodyOutcome m m' a o := by
  obtain ⟨m', o, hpost⟩ := hA.validateBody m a hpre
  exact ⟨m', o, validateBody_outcome_of_post hpost⟩

theorem gapRecover_consume (hA : ExternalAssumptions) {m : Mem} {a : GapRecoverArgs}
    (hpre : GapRecoverPre m a) : ∃ m' o, GapRecoverOutcome m m' a o := by
  obtain ⟨m', o, hpost⟩ := hA.gapRecover m a hpre
  exact ⟨m', o, gapRecover_outcome_of_post hpost⟩

/-! ## Per-phase assemblies -/

/-- All six recorded `walkBody` extern call sites, one outcome per site,
grouped by callee kind (validate, the three scans, string body, source offset);
this is not table order: `llzig_validate_body` 308; `llzig_body_scan` 319,
366, 391; `llzig_string_body` 347; `llzig_source_offset` 373. The three line
equations are what tie the argument positions to the three recorded scan rows;
they are hypotheses because one site type serves the three instances. Each
outcome is the caller's extern assumption at that instance's site; the sites are
the caller's per-instance records, and identifying them with the pinned call
expressions is a call-site fact this lemma does not derive. -/
theorem walkBody_externOutcomes (hA : ExternalAssumptions) {i : BodyInput}
    {s : PhaseState} (hpre : walkBodyContract.pre i s)
    (ve : ValidateBodySite i) (bs₁ bs₂ bs₃ : BodyScanSite i)
    (sb : StringBodySite i) (so : SourceOffsetSite i)
    (hline₁ : bs₁.call.line = 319) (hline₂ : bs₂.call.line = 366)
    (hline₃ : bs₃.call.line = 391) :
    (∃ m₁ o₁, ValidateBodyOutcome ve.mem m₁ ve.arg o₁) ∧
    (∃ m₂ o₂, BodyScanOutcome bs₁.mem m₂ bs₁.arg o₂) ∧
    (∃ m₃ o₃, BodyScanOutcome bs₂.mem m₃ bs₂.arg o₃) ∧
    (∃ m₄ o₄, BodyScanOutcome bs₃.mem m₄ bs₃.arg o₄) ∧
    (∃ m₅ o₅, StringBodyOutcome sb.mem m₅ sb.arg o₅) ∧
    (∃ m₆ o₆, SourceOffsetOutcome so.mem m₆ so.arg o₆) :=
  ⟨validateBody_consume hA (ve.contractPre hpre),
   bodyScan_consume hA (bs₁.contractPre hpre),
   bodyScan_consume hA (bs₂.contractPre hpre),
   bodyScan_consume hA (bs₃.contractPre hpre),
   stringBody_consume hA (sb.contractPre hpre),
   sourceOffset_consume hA (so.contractPre hpre)⟩

/-- All three recorded `scalarAt` extern call sites (`llzig_gap_recover` 707, 735,
744): one outcome per site. The three line equations are what tie the
argument positions to the three recorded rows; they are hypotheses because one
site type serves the three instances. -/
theorem scalarAt_externOutcomes (hA : ExternalAssumptions) {i : ScalarInput}
    {s : PhaseState} (hpre : scalarAtContract.pre i s)
    (s₁ s₂ s₃ : GapRecoverSite i)
    (hline₁ : s₁.call.line = 707) (hline₂ : s₂.call.line = 735)
    (hline₃ : s₃.call.line = 744) :
    (∃ m₁ o₁, GapRecoverOutcome s₁.mem m₁ s₁.arg o₁) ∧
    (∃ m₂ o₂, GapRecoverOutcome s₂.mem m₂ s₂.arg o₂) ∧
    (∃ m₃ o₃, GapRecoverOutcome s₃.mem m₃ s₃.arg o₃) :=
  ⟨gapRecover_consume hA (s₁.contractPre hpre),
   gapRecover_consume hA (s₂.contractPre hpre),
   gapRecover_consume hA (s₃.contractPre hpre)⟩

/-! ## Phase-vocabulary re-readings -/

/-- The validator's four refusal codes are the phase's four body reject reasons. -/
theorem validateBody_reasons {m m' : Mem} {a : ValidateBodyArgs} {o : ValidateBodyOut}
    (h : ValidateBodyOutcome m m' a o) (hret : o.ret = 0) :
    o.reason = LoadsReason.badEscape.toCInt ∨
    o.reason = LoadsReason.unpairedSurrogate.toCInt ∨
    o.reason = LoadsReason.controlCharacter.toCInt ∨
    o.reason = LoadsReason.noncharacter.toCInt := by
  obtain ⟨hr, -, -, -, -, -, -⟩ := h.refuse hret
  rcases hr with h' | h' | h' | h'
  · exact Or.inl (by rw [h']; rfl)
  · exact Or.inr (Or.inl (by rw [h']; rfl))
  · exact Or.inr (Or.inr (Or.inl (by rw [h']; rfl)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h']; rfl)))

/-- The same four codes are exactly the `bodyRejectReasons` list. -/
theorem validateBody_reasons_mem {m m' : Mem} {a : ValidateBodyArgs} {o : ValidateBodyOut}
    (h : ValidateBodyOutcome m m' a o) (hret : o.ret = 0) :
    o.reason ∈ bodyRejectReasons.map LoadsReason.toCInt := by
  rcases validateBody_reasons h hret with h' | h' | h' | h' <;>
    simp [bodyRejectReasons, h']

/-- A reported scalar refusal lies inside the scalar's source span, in the phase's
own coordinates, and a clean scalar clears the offset. -/
theorem gapRecover_refusal {i : ScalarInput} {site : GapRecoverSite i} {m' : Mem}
    {o : GapRecoverOut} (h : GapRecoverOutcome site.mem m' site.arg o) :
    (o.hasErr = 1 → i.p ≤ o.errOff ∧ o.errOff ≤ i.base.n) ∧
    (o.hasErr = 0 → o.errOff = 0) := by
  refine ⟨?_, h.cleanClears⟩
  intro h1
  have hr := h.refuseInSpan h1
  rw [site.posEq, site.nEq] at hr
  exact hr

#print axioms stringBody_outcome_of_post
#print axioms bodyScan_outcome_of_post
#print axioms sourceOffset_outcome_of_post
#print axioms validateBody_outcome_of_post
#print axioms gapRecover_outcome_of_post
#print axioms stringBody_consume
#print axioms bodyScan_consume
#print axioms sourceOffset_consume
#print axioms validateBody_consume
#print axioms gapRecover_consume
#print axioms walkBody_externOutcomes
#print axioms scalarAt_externOutcomes
#print axioms validateBody_reasons
#print axioms validateBody_reasons_mem
#print axioms gapRecover_refusal

end Zjson.ParserProof.Consume
