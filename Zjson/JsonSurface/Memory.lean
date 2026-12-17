/-
Memory facts for the JSON escape list, the input spans and the tape.

Three models are involved, and this module proves facts in each *separately*:

* the tape and its count, modelled as `PtrDesc`/`Ptr` over `Heap`
  (`Zjson.Writer.PushRecDefs`), where `PushRecPre` bounds the writer's own
  cursor;
* the walk's `ep`/`xp`/`doc`/`win`/`scratch` buffers, modelled twice — as
  `List Nat` read through the total-index functions of `ParserProof`, and as
  allocation extents plus a byte map in the snapshot model (`World`/`Layout`);
* `EExpr.loadByte`, modelled as `Slice.read?` over `Heap` in the extended
  machine (`Zjson.JsonSurface.DenoteExt`).

Proved here: region arithmetic, permission monotonicity for the snapshot
layout, the concrete subregions of each walk buffer, the list-length bounds of
the phase model, the flat-`Mem` containment the extern preconditions imply, the
writer's checked tape write and count read, and the checked-read bridge for
`loadByte`.

Not proved here, and not to be composed with the facts above: any
correspondence between the `List` model, the snapshot `Mem` model and the
`Heap` model; any claim about a C or Zig body; any whole-walk, whole-writer or
compiled-program memory-safety claim; any `NoMemFault` instance. The
snapshot-to-compiled-state correspondence remains the residual assumption
recorded in `Zjson/ParserProof/SourceModel/Layout.lean`.
-/
import Zjson.Core.Basic
import Zjson.Semantics.Model.Access
import Zjson.Semantics.Exec.MemSafe
import Zjson.Externs.Contracts
import Zjson.ParserProof.Core.State
import Zjson.ParserProof.Consume.Defs
import Zjson.ParserProof.ModelFull.Containers
import Zjson.ParserProof.SourceModel.Layout
import Zjson.ParserProof.SourceModel.Sites
import Zjson.ParserProof.SourceModel.Witness
import Zjson.Writer.PushRecProof
import Zjson.JsonSurface.DenoteExt.Core

namespace Zjson.Externs

/-! ## Region arithmetic -/

/-- Containment composes: a region inside a region inside another is inside
the outermost. -/
theorem Region.within_trans {r s t : Region}
    (h₁ : Region.within r s) (h₂ : Region.within s t) : Region.within r t :=
  ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₂.2 h₁.2⟩

/-- A byte below the region's length lies inside the region. -/
theorem Region.within_byte {r : Region} {p : Nat} (hp : p < r.len) :
    Region.within r ⟨r.start + p, 1⟩ := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  show r.start + p + 1 ≤ r.start + r.len
  omega

/-- A four-byte word at `4 * k` lies inside the region when the region is long
enough for the word. -/
theorem Region.within_word32 {r : Region} {k : Nat} (hk : 4 * (k + 1) ≤ r.len) :
    Region.within r ⟨r.start + 4 * k, 4⟩ := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  show r.start + 4 * k + 4 ≤ r.start + r.len
  omega

/-- An eight-byte word at `8 * k` lies inside the region when the region is long
enough for the word. -/
theorem Region.within_word64 {r : Region} {k : Nat} (hk : 8 * (k + 1) ≤ r.len) :
    Region.within r ⟨r.start + 8 * k, 8⟩ := by
  refine ⟨Nat.le_add_right _ _, ?_⟩
  show r.start + 8 * k + 8 ≤ r.start + r.len
  omega

/-! ## Flat-`Mem` containment

The extern preconditions are stated over the flat `Mem` of
`Zjson.Externs.Contracts`. These four facts place the regions those
preconditions read inside the regions they make readable. They state
containment only: `Mem.readable`/`Mem.writable` are abstract predicates with no
monotonicity, so no permission on the inner region is derived here.
-/

/-- The escaped word at `k < nxp` lies inside the escape table region
`StringBodyPre` makes readable. -/
theorem StringBodyPre.xp_word_within (m : Mem) (a : StringBodyArgs)
    (h : StringBodyPre m a) {k : Nat} (hk : k < a.nxp) :
    Region.within ⟨a.xp, 4 * a.nxp⟩ ⟨a.xp + 4 * k, 4⟩ :=
  Region.within_word32 (r := ⟨a.xp, 4 * a.nxp⟩) (k := k) (by
    show 4 * (k + 1) ≤ 4 * a.nxp
    omega)

/-- The body span `⟨p, len⟩` lies inside the padded window region
`StringBodyPre` makes readable. -/
theorem StringBodyPre.body_within (m : Mem) (a : StringBodyArgs)
    (h : StringBodyPre m a) :
    Region.within ⟨a.base, a.n + 31⟩ ⟨a.p, a.len⟩ := by
  obtain ⟨_, _, hp, _, hplen, _⟩ := h
  refine ⟨?_, ?_⟩
  · show a.base ≤ a.p
    omega
  · show a.p + a.len ≤ a.base + (a.n + 31)
    omega

/-- The escaped word at `k < nxp` lies inside the escape table region
`ValidateBodyPre` makes readable. -/
theorem ValidateBodyPre.xp_word_within (m : Mem) (a : ValidateBodyArgs)
    (h : ValidateBodyPre m a) {k : Nat} (hk : k < a.nxp) :
    Region.within ⟨a.xp, 4 * a.nxp⟩ ⟨a.xp + 4 * k, 4⟩ :=
  Region.within_word32 (r := ⟨a.xp, 4 * a.nxp⟩) (k := k) (by
    show 4 * (k + 1) ≤ 4 * a.nxp
    omega)

/-- The body span `⟨win + quote + 1, close - quote - 1⟩` lies inside the
window region `⟨win, close⟩` `ValidateBodyPre` makes readable. -/
theorem ValidateBodyPre.body_within (m : Mem) (a : ValidateBodyArgs)
    (h : ValidateBodyPre m a) :
    Region.within ⟨a.win, a.close⟩ ⟨a.win + a.quote + 1, a.close - a.quote - 1⟩ := by
  obtain ⟨hq, _⟩ := h
  refine ⟨?_, ?_⟩
  · show a.win ≤ a.win + a.quote + 1
    omega
  · show a.win + a.quote + 1 + (a.close - a.quote - 1) ≤ a.win + a.close
    omega

end Zjson.Externs

namespace Zjson.ParserProof.SourceModel

open Zjson.Externs

/-! ## Layout monotonicity -/

/-- A subregion of a readable region is readable. -/
theorem Layout.readable_mono {L : Layout} {r s : Region}
    (hr : L.readable r) (h : Region.within r s) : L.readable s := by
  obtain ⟨b, hb⟩ := hr
  exact ⟨b, Region.within_trans hb h⟩

/-- A subregion of a writable region is writable. -/
theorem Layout.writable_mono {L : Layout} {r s : Region}
    (hr : L.writable r) (h : Region.within r s) : L.writable s := by
  obtain ⟨b, hw, hb⟩ := hr
  exact ⟨b, hw, Region.within_trans hb h⟩

/-! ## World subregions

Each fact is a `Mem` read or write permission on `World.mem W` for the
subregion the walk actually addresses, obtained from the allocation coverage
`WorldWF.covers` and the buffer's minimum length `Buf.minLen`.
-/

/-- A document byte below `n` is readable. -/
theorem World.doc_readable_byte (W : World) (h : WorldWF W) {p : Nat} (hp : p < W.n) :
    (World.mem W).readable ⟨(W.ext .doc).start + p, 1⟩ := by
  refine readable_of_within (L := World.layout W) (b := .doc) ?_
  show Region.within (W.ext .doc) ⟨(W.ext .doc).start + p, 1⟩
  refine within_of_minLen h (Nat.le_add_right _ _) ?_
  show (W.ext .doc).start + p + 1 ≤ (W.ext .doc).start + W.n
  omega

/-- A window byte below `n + 31` is readable. -/
theorem World.win_readable_byte (W : World) (h : WorldWF W) {p : Nat}
    (hp : p < W.n + 31) :
    (World.mem W).readable ⟨(W.ext .win).start + p, 1⟩ := by
  refine readable_of_within (L := World.layout W) (b := .win) ?_
  show Region.within (W.ext .win) ⟨(W.ext .win).start + p, 1⟩
  refine within_of_minLen h (Nat.le_add_right _ _) ?_
  show (W.ext .win).start + p + 1 ≤ (W.ext .win).start + (W.n + 31)
  omega

/-- The escape-table word at `k < nxp` is readable. -/
theorem World.xp_readable_word32 (W : World) (h : WorldWF W) {k : Nat} (hk : k < W.nxp) :
    (World.mem W).readable ⟨(W.ext .xp).start + 4 * k, 4⟩ := by
  refine readable_of_within (L := World.layout W) (b := .xp) ?_
  show Region.within (W.ext .xp) ⟨(W.ext .xp).start + 4 * k, 4⟩
  refine within_of_minLen h (Nat.le_add_right _ _) ?_
  show (W.ext .xp).start + 4 * k + 4 ≤ (W.ext .xp).start + 4 * W.nxp
  omega

/-- The entry-array word at `k < ixLen` is readable. -/
theorem World.ep_readable_word32 (W : World) (h : WorldWF W) {k : Nat} (hk : k < W.ixLen) :
    (World.mem W).readable ⟨(W.ext .ep).start + 4 * k, 4⟩ := by
  refine readable_of_within (L := World.layout W) (b := .ep) ?_
  show Region.within (W.ext .ep) ⟨(W.ext .ep).start + 4 * k, 4⟩
  refine within_of_minLen h (Nat.le_add_right _ _) ?_
  show (W.ext .ep).start + 4 * k + 4 ≤ (W.ext .ep).start + 4 * W.ixLen
  omega

/-- A scratch prefix up to the destination length is writable. -/
theorem World.scratch_writable (W : World) (h : WorldWF W) {len : Nat}
    (hlen : len ≤ W.close - W.quote - 1 + 64) :
    (World.mem W).writable ⟨(W.ext .scratch).start, len⟩ := by
  refine writable_of_within (L := World.layout W) (b := .scratch) (by decide) ?_
  show Region.within (W.ext .scratch) ⟨(W.ext .scratch).start, len⟩
  refine within_of_minLen h (Nat.le_refl _) ?_
  show (W.ext .scratch).start + len ≤
    (W.ext .scratch).start + (W.close - W.quote - 1 + 64)
  omega

end Zjson.ParserProof.SourceModel

namespace Zjson.ParserProof.Core

/-! ## Phase index bounds

The total-index model reads `doc`, `win`, `xp` and `ep` with `getD`/`epAt`.
These facts show the reads are at a real list element under `PhasePre`, and
that the staged entry inside the array is the list element rather than the
sentinel `n`.
-/

/-- Below `i.n` the document has a byte. -/
theorem PhasePre.doc_lt {i : PhaseInput} {s : PhaseState} (h : PhasePre i s) {p : Nat}
    (hp : p < i.n) : p < s.doc.length :=
  Nat.lt_of_lt_of_le hp h.docLen

/-- Below `i.n` the window has a byte. -/
theorem PhasePre.win_lt {i : PhaseInput} {s : PhaseState} (h : PhasePre i s) {p : Nat}
    (hp : p < i.n) : p < s.win.length :=
  Nat.lt_of_lt_of_le hp h.winLen

/-- Below `i.n` the document and window bytes agree. -/
theorem PhasePre.getD_agree {i : PhaseInput} {s : PhaseState} (h : PhasePre i s) {p : Nat}
    (hp : p < i.n) : s.doc.getD p 0 = s.win.getD p 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have hs := congrArg (fun l => l[p]?) h.surfaceAgree
  rw [List.getElem?_take_of_lt hp, List.getElem?_take_of_lt hp] at hs
  rw [hs]

/-- Below `i.nxp` the escape list has a slot. -/
theorem PhasePre.xp_slot_lt {i : PhaseInput} {s : PhaseState} (h : PhasePre i s) {k : Nat}
    (hk : k < i.nxp) : k < i.xp.length :=
  Nat.lt_of_lt_of_le hk h.xpLen

/-- Below `i.n + 8` the entry array has a slot. -/
theorem PhasePre.ep_slot_lt {i : PhaseInput} {s : PhaseState} (h : PhasePre i s) {k : Nat}
    (hk : k < i.n + 8) : k < i.ep.length :=
  Nat.lt_of_lt_of_le hk h.epLen

/-- Inside the staged array `epAt` is the list element, not the sentinel. -/
theorem PhasePre.epAt_of_slot {i : PhaseInput} {s : PhaseState} (h : PhasePre i s) {k : Nat}
    (hk : k < i.n + 8) :
    Zjson.ParserProof.ModelFull.epAt i k = i.ep.getD k 0 :=
  Zjson.ParserProof.ModelFull.epAt_of_lt (PhasePre.ep_slot_lt h hk)

end Zjson.ParserProof.Core

namespace Zjson.Writer

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.JsonSurface.DenoteExt

/-! ## Tape and count -/

/-- The writer's tape write at its own cursor is checked: `PushRecPre` bounds
the cursor inside the tape allocation for the element type `u64`. -/
theorem PushRecPre.checkedPtrWrite {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hp : PushRecPre env h rec cnt tag start stop k capacity ws) :
    CheckedPtrWrite rec h k := by
  unfold CheckedPtrWrite
  obtain ⟨a, ha, hcap⟩ := hp.tapeExtent
  have hb8 : rec.elem.bytes = 8 := by rw [hp.recElem]; rfl
  have hle : rec.offset + k * 8 + 8 ≤ a.extent := by
    have hcap' : rec.offset + capacity * 8 ≤ a.extent := by simpa [hb8] using hcap
    have hk' : (k + 1) * 8 ≤ capacity * 8 :=
      Nat.mul_le_mul_right 8 (Nat.succ_le_of_lt hp.roomBound)
    omega
  simp [Ptr.writeFault?, hp.recWritable, ha, hb8, hle]

/-- The writer's count read is checked: the precondition's `countValue` is an
actual `Ptr.read?` result at the count cell. -/
theorem PushRecPre.checkedPtrRead {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hp : PushRecPre env h rec cnt tag start stop k capacity ws) :
    CheckedPtrRead cnt h 0 :=
  Zjson.Semantics.Exec.checkedPtrRead_iff.mp ⟨k, hp.countValue⟩

end Zjson.Writer

namespace Zjson.JsonSurface.DenoteExt

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.Semantics.Exec

/-! ## `loadByte` -/

/-- A successful slice read is what the `loadByte` expression evaluates. -/
theorem evalE_loadByte_of_read {l : EEnv} {h : Heap} {span : Span} {sl i : EExpr}
    {sd : SliceDesc} {iv : EValue} {k : Nat} {b : UInt8}
    (hsl : evalE l h sl = .ok (.slice sd)) (hi : evalE l h i = .ok iv)
    (hiv : iv.toNat? = some k) (hb : Slice.read? sd h k = .ok b) :
    evalE l h (.loadByte span sl i) = .ok (.scalar (.u8 b)) := by
  simp only [evalE, hsl, hi, hiv, hb]

/-- A checked slice read makes the `loadByte` evaluation return some `u8`
value, with no memory fault. -/
theorem evalE_loadByte_of_checked {l : EEnv} {h : Heap} {span : Span} {sl i : EExpr}
    {sd : SliceDesc} {iv : EValue} {k : Nat}
    (hsl : evalE l h sl = .ok (.slice sd)) (hi : evalE l h i = .ok iv)
    (hiv : iv.toNat? = some k) (hc : CheckedRead sd h k) :
    ∃ b : UInt8, evalE l h (.loadByte span sl i) = .ok (.scalar (.u8 b)) := by
  obtain ⟨b, hb⟩ :=
    (Zjson.Semantics.Exec.checkedRead_iff (s := sd) (h := h) (i := k)).mpr hc
  exact ⟨b, evalE_loadByte_of_read hsl hi hiv hb⟩

end Zjson.JsonSurface.DenoteExt

/-! ## Non-triviality witnesses -/

open Zjson.Core
open Zjson.Externs
open Zjson.Semantics.Model
open Zjson.Semantics.Exec
open Zjson.ParserProof.Core
open Zjson.ParserProof.SourceModel
open Zjson.ParserProof.Consume (stringBody_pre_of validateBody_pre_of)
open Zjson.Writer
open Zjson.JsonSurface.DenoteExt

/-! ### Region arithmetic -/

example : Region.within (⟨0, 4⟩ : Region) ⟨1, 2⟩ := by
  simp [Region.within, Region.end]

/-- The containment relation is not vacuous: a short region does not contain a
span reaching past its end. -/
example : ¬ Region.within (⟨0, 4⟩ : Region) ⟨3, 2⟩ := by
  simp [Region.within, Region.end]

example : Region.within (⟨0, 8⟩ : Region) ⟨1, 4⟩ :=
  Region.within_trans (r := ⟨0, 8⟩) (s := ⟨0, 6⟩)
    (by simp [Region.within, Region.end]) (by simp [Region.within, Region.end])

example : Region.within (⟨10, 4⟩ : Region) ⟨10 + 2, 1⟩ :=
  Region.within_byte (r := ⟨10, 4⟩) (p := 2) (by decide)

example : Region.within (⟨10, 12⟩ : Region) ⟨10 + 4 * 2, 4⟩ :=
  Region.within_word32 (r := ⟨10, 12⟩) (k := 2) (by decide)

example : Region.within (⟨10, 24⟩ : Region) ⟨10 + 8 * 2, 8⟩ :=
  Region.within_word64 (r := ⟨10, 24⟩) (k := 2) (by decide)

/-! ### Layout monotonicity -/

/-- A concrete layout: one extent `⟨0, 8⟩` shared by every buffer name. -/
private def layoutWitness : Layout := { bytes := fun _ => 0, ext := fun _ => ⟨0, 8⟩ }

example : layoutWitness.readable (⟨0, 4⟩ : Region) :=
  ⟨.doc, by simp [Region.within, Region.end, layoutWitness]⟩

example : layoutWitness.readable (⟨2, 2⟩ : Region) :=
  Layout.readable_mono (r := ⟨0, 4⟩) (s := ⟨2, 2⟩)
    ⟨.doc, by simp [Region.within, Region.end, layoutWitness]⟩
    (by simp [Region.within, Region.end])

example : layoutWitness.writable (⟨0, 4⟩ : Region) :=
  ⟨.scratch, by decide, by simp [Region.within, Region.end, layoutWitness]⟩

example : layoutWitness.writable (⟨2, 2⟩ : Region) :=
  Layout.writable_mono (r := ⟨0, 4⟩) (s := ⟨2, 2⟩)
    ⟨.scratch, by decide, by simp [Region.within, Region.end, layoutWitness]⟩
    (by simp [Region.within, Region.end])

/-! ### World subregions at the concrete snapshot -/

example : (World.mem witnessWorld).readable ⟨(witnessWorld.ext .doc).start + 0, 1⟩ :=
  World.doc_readable_byte witnessWorld witnessWorldWF (by decide)

example : (World.mem witnessWorld).readable ⟨(witnessWorld.ext .win).start + 5, 1⟩ :=
  World.win_readable_byte witnessWorld witnessWorldWF (by decide)

example : (World.mem witnessWorld).readable ⟨(witnessWorld.ext .xp).start + 4 * 1, 4⟩ :=
  World.xp_readable_word32 witnessWorld witnessWorldWF (by decide)

example : (World.mem witnessWorld).readable ⟨(witnessWorld.ext .ep).start + 4 * 13, 4⟩ :=
  World.ep_readable_word32 witnessWorld witnessWorldWF (by decide)

example : (World.mem witnessWorld).writable ⟨(witnessWorld.ext .scratch).start, 67⟩ :=
  World.scratch_writable witnessWorld witnessWorldWF (by decide)

/-! ### Phase index bounds -/

private def phaseWitnessState : PhaseState :=
  { doc := [0x31, 0x32, 0x33, 0x34]
    win := [0x31, 0x32, 0x33, 0x34]
    scratch := []
    tape := []
    count := 0
    capacity := 4
    anyHi := false
    error := none
    refusal := none }

private def phaseWitnessInput : PhaseInput :=
  { n := 4
    ep := List.replicate 12 1
    xp := [1, 1]
    nxp := 2
    depthLimit := 520 }

private theorem phaseWitnessPre : PhasePre phaseWitnessInput phaseWitnessState where
  tapeCount := rfl
  room := by decide
  docLen := by decide
  winLen := by decide
  surfaceAgree := rfl
  epLen := by decide
  xpLen := by decide
  depthBound := by decide

example : (0 : Nat) < phaseWitnessState.doc.length :=
  PhasePre.doc_lt phaseWitnessPre (by decide)

example : (0 : Nat) < phaseWitnessState.win.length :=
  PhasePre.win_lt phaseWitnessPre (by decide)

example : phaseWitnessState.doc.getD 0 0 = phaseWitnessState.win.getD 0 0 :=
  PhasePre.getD_agree phaseWitnessPre (by decide)

example : (1 : Nat) < phaseWitnessInput.xp.length :=
  PhasePre.xp_slot_lt phaseWitnessPre (by decide)

example : (11 : Nat) < phaseWitnessInput.ep.length :=
  PhasePre.ep_slot_lt phaseWitnessPre (by decide)

example : Zjson.ParserProof.ModelFull.epAt phaseWitnessInput 11 =
    phaseWitnessInput.ep.getD 11 0 :=
  PhasePre.epAt_of_slot phaseWitnessPre (by decide)

/-! ### Flat-`Mem` containment -/

private theorem stringBodyPreWitness :
    StringBodyPre (World.mem witnessWorld) (stringBodyArg witnessWorld.env) :=
  stringBody_pre_of (by decide) (by decide) ⟨by decide, by decide⟩
    (stringBodyMemPre_of_world witnessWorld witnessWorldWF)

private theorem validateBodyPreWitness :
    ValidateBodyPre (World.mem witnessWorld) (validateBodyArg witnessWorld.env) :=
  validateBody_pre_of (by decide) (validateBodyMemPre_of_world witnessWorld witnessWorldWF)

example : Region.within
    ⟨(stringBodyArg witnessWorld.env).xp, 4 * (stringBodyArg witnessWorld.env).nxp⟩
    ⟨(stringBodyArg witnessWorld.env).xp + 4 * 0, 4⟩ :=
  StringBodyPre.xp_word_within _ _ stringBodyPreWitness (by decide)

example : Region.within
    ⟨(stringBodyArg witnessWorld.env).base, (stringBodyArg witnessWorld.env).n + 31⟩
    ⟨(stringBodyArg witnessWorld.env).p, (stringBodyArg witnessWorld.env).len⟩ :=
  StringBodyPre.body_within _ _ stringBodyPreWitness

example : Region.within
    ⟨(validateBodyArg witnessWorld.env).xp, 4 * (validateBodyArg witnessWorld.env).nxp⟩
    ⟨(validateBodyArg witnessWorld.env).xp + 4 * 1, 4⟩ :=
  ValidateBodyPre.xp_word_within _ _ validateBodyPreWitness (by decide)

example : Region.within
    ⟨(validateBodyArg witnessWorld.env).win, (validateBodyArg witnessWorld.env).close⟩
    ⟨(validateBodyArg witnessWorld.env).win + (validateBodyArg witnessWorld.env).quote + 1,
      (validateBodyArg witnessWorld.env).close - (validateBodyArg witnessWorld.env).quote - 1⟩ :=
  ValidateBodyPre.body_within _ _ validateBodyPreWitness

/-! ### Tape and count at the writer fixture -/

example : CheckedPtrWrite Zjson.JsonSurface.Writer.writerRecDesc
    Zjson.JsonSurface.Writer.writerHeap 1 :=
  PushRecPre.checkedPtrWrite pushRecPre_witness

example : CheckedPtrRead Zjson.JsonSurface.Writer.writerCountDesc
    Zjson.JsonSurface.Writer.writerHeap 0 :=
  PushRecPre.checkedPtrRead pushRecPre_witness

/-! ### `loadByte` at a live one-byte slice -/

private def loadByteHeap : Heap :=
  ⟨fun _ => some ⟨1, fun _ => 0x41, fun _ => true⟩⟩

private def loadByteSlice : SliceDesc := ⟨0, 0, 1, .readOnly⟩

private def loadByteEnv : EEnv := [⟨0, .slice loadByteSlice, .const⟩]

example :
    evalE loadByteEnv loadByteHeap
        (.loadByte ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .sliceConstU8) (.u8Lit ⟨0, 0⟩ 0)) =
      .ok (.scalar (.u8 0x41)) :=
  evalE_loadByte_of_read rfl rfl rfl rfl

example : ∃ b : UInt8,
    evalE loadByteEnv loadByteHeap
        (.loadByte ⟨0, 0⟩ (.local ⟨0, 0⟩ 0 .sliceConstU8) (.u8Lit ⟨0, 0⟩ 0)) =
      .ok (.scalar (.u8 b)) :=
  evalE_loadByte_of_checked rfl rfl rfl (by unfold CheckedRead; decide)

/-- The read predicate is not vacuous: the same one-byte slice has no checked
read past its length. -/
example : ¬ CheckedRead (⟨0, 0, 1, .readOnly⟩ : Slice) loadByteHeap 1 := by
  unfold CheckedRead
  decide

/-! ## Axiom census -/

#print axioms Zjson.Externs.Region.within_trans
#print axioms Zjson.Externs.Region.within_byte
#print axioms Zjson.Externs.Region.within_word32
#print axioms Zjson.Externs.Region.within_word64
#print axioms Zjson.Externs.StringBodyPre.xp_word_within
#print axioms Zjson.Externs.StringBodyPre.body_within
#print axioms Zjson.Externs.ValidateBodyPre.xp_word_within
#print axioms Zjson.Externs.ValidateBodyPre.body_within
#print axioms Zjson.ParserProof.SourceModel.Layout.readable_mono
#print axioms Zjson.ParserProof.SourceModel.Layout.writable_mono
#print axioms Zjson.ParserProof.SourceModel.World.doc_readable_byte
#print axioms Zjson.ParserProof.SourceModel.World.win_readable_byte
#print axioms Zjson.ParserProof.SourceModel.World.xp_readable_word32
#print axioms Zjson.ParserProof.SourceModel.World.ep_readable_word32
#print axioms Zjson.ParserProof.SourceModel.World.scratch_writable
#print axioms Zjson.ParserProof.Core.PhasePre.doc_lt
#print axioms Zjson.ParserProof.Core.PhasePre.win_lt
#print axioms Zjson.ParserProof.Core.PhasePre.getD_agree
#print axioms Zjson.ParserProof.Core.PhasePre.xp_slot_lt
#print axioms Zjson.ParserProof.Core.PhasePre.ep_slot_lt
#print axioms Zjson.ParserProof.Core.PhasePre.epAt_of_slot
#print axioms Zjson.Writer.PushRecPre.checkedPtrWrite
#print axioms Zjson.Writer.PushRecPre.checkedPtrRead
#print axioms Zjson.JsonSurface.DenoteExt.evalE_loadByte_of_read
#print axioms Zjson.JsonSurface.DenoteExt.evalE_loadByte_of_checked
