/-
# The staging body-safety premise

The ReleaseFast entry reads a body span at each string-opening entry. The body
oracle is not a consequence of the staging contract: `noncharHi` is a Boolean
field, and a raw noncharacter document is valid UTF-8 and therefore reaches the
model step. This module names the premise under which the oracle is produced.
It has three components, each carried rather than derived:

* `StagedBodySpan` — at every string-opening entry the entry array's next
  position is the delimiter scan's closing quote (`RawSpanOk`). R2's
  `StagedReadable` does not imply this.
* `StagedBodyUtf8` — every read body is valid UTF-8. The staging gate is on the
  whole document; the per-body slice form is a separate alignment obligation.
* `StagedBodyNoNoncharacter` — the policy scan finds no noncharacter in every
  read body. The nopol and empty arms derive it from `any_hi = false` and
  `StagedPrefilterSound`, the named soundness of the unmodelled C prefilter
  `tw_has_nonchar_byte`.
-/
import Zjson.ReleaseFast.Staging.Entry
import Zjson.ParserProof.StringBytes.RawSpan
import Zjson.ParserProof.StringBytes.Composition
import Zjson.ParserProof.StringBytes.PolicyScan
import Zjson.ParserProof.StringBody.Domains
import Zjson.ParserProof.ModelFull.GapTrailing
import Zjson.ParserProof.ReferenceFull.BodyBridge

set_option autoImplicit false

namespace Zjson.ReleaseFast.Body

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.StringBody
open Zjson.ParserProof.StringBytes
open Zjson.ReleaseFast.Staging

/-- Every string-opening entry the walk reads is a terminated raw span: the
delimiter scan at the entry's position returns the next entry's position, the
entry byte is the opening quote, the closing position is inside the document,
and every document byte is below `256`. -/
structure StagedBodySpan (st : Staged) : Prop where
  spanOk : ∀ k, k < st.ep.length →
    (alignCarry (docU8 st.doc st.n) (ModelFull.epAt (stagedBase st) k)).inside = false →
    st.doc.getD (ModelFull.epAt (stagedBase st) k) 0 = 0x22 →
    RawSpanOk st.doc st.n
      (ModelFull.epAt (stagedBase st) k)
      (ModelFull.epAt (stagedBase st) (k + 1))

/-- Every body the walk reads is valid UTF-8. The staging gate is on the whole
document; this is its per-body form, carried because the slice derivation is a
separate geometry obligation. -/
def StagedBodyUtf8 (st : Staged) : Prop :=
  ∀ k, k < st.ep.length →
    (alignCarry (docU8 st.doc st.n) (ModelFull.epAt (stagedBase st) k)).inside = false →
    st.doc.getD (ModelFull.epAt (stagedBase st) k) 0 = 0x22 →
    utf8Ok (bodyList st.doc
      (ModelFull.epAt (stagedBase st) k)
      (ModelFull.epAt (stagedBase st) (k + 1))) = true

/-- The policy scan finds no noncharacter in any body the walk reads. This is
the second half of the premise; the model's `noncharHi` field carries no
byte-level meaning, so it is not derivable from R2. -/
def StagedBodyNoNoncharacter (st : Staged) : Prop :=
  ∀ k, k < st.ep.length →
    (alignCarry (docU8 st.doc st.n) (ModelFull.epAt (stagedBase st) k)).inside = false →
    st.doc.getD (ModelFull.epAt (stagedBase st) k) 0 = 0x22 →
    (twBodyScan (bodyList st.doc
      (ModelFull.epAt (stagedBase st) k)
      (ModelFull.epAt (stagedBase st) (k + 1)))).nonchar = false

/-- The named staging/body-safety premise: terminated raw spans, a valid UTF-8
body, and no policy noncharacter in every read body. -/
structure StagedBodySafe (st : Staged) : Prop where
  span : StagedBodySpan st
  utf8 : StagedBodyUtf8 st
  noncharacter : StagedBodyNoNoncharacter st

/-- The unmodelled C prefilter is sound on this staged state: `any_hi = false`
certifies that no read body carries a policy noncharacter. -/
def StagedPrefilterSound (st : Staged) : Prop :=
  st.anyHi = false → StagedBodyNoNoncharacter st

/-- The nopol and empty arms derive the safety premise from the prefilter
soundness and the dispatch carry. -/
theorem stagedBodySafe_of_prefilter {st : Staged} (hspan : StagedBodySpan st)
    (hutf : StagedBodyUtf8 st) (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = false) : StagedBodySafe st :=
  ⟨hspan, hutf, hpref hany⟩

end Zjson.ReleaseFast.Body
