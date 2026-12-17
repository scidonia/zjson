/-
# The construction and initialization record

The pinned walk writes the `Ctx` literal's volatile cells, its depth limit, and
its read base, then resets the public error; re-initialization reads back only
the immutable inputs. `initOf` records exactly those cells and `reinitFrom`
the retained ones, so a recorded call's identity cannot be moved by
re-initialization.

Anchors: `walk.zig:787` (read base selection), `:789-810` (`count`, `any_hi`,
refusal cells, `k`, `xj`, `depth_lim`), `:812-814` (first error reset),
`walk.zig:88` and `Zjson/ParserProof/Core/Inventory.lean:204`
(`maxDepthBound = 520`).
-/
import Zjson.ParserProof.Provenance.Ptr
import Zjson.ParserProof.Provenance.Identity
import Zjson.ParserProof.Core.State

set_option autoImplicit false

namespace Zjson.ParserProof.Provenance

open Zjson.ParserProof.Core

/-- Which allocation the parser's read base names. -/
inductive ReadBase where
  | doc
  | win
deriving DecidableEq, Repr

/-- The immutable construction inputs. -/
structure Ctor where
  paddedBase : Bool
  anyHi : Bool
  limMaxDepth : Nat
  n : Nat
  docPtr : Ptr
  winPtr : Ptr
deriving Repr

/-- The initialized phase state's recorded cells. -/
structure InitState where
  count : Nat
  anyHi : Bool
  refuseReason : Nat
  refuseOffset : Nat
  k : Nat
  xj : Nat
  depthLim : Nat
  n : Nat
  readBase : ReadBase
  docPtr : Ptr
  winPtr : Ptr
  readPtr : Ptr
  error : LoadsError
  identities : List CallIdentity
deriving Repr

/-- The pinned construction: zeroed volatile cells, the depth bound, the
selected read base and read pointer, and the identity table. -/
def initOf (c : Ctor) : InitState where
  count := 0
  anyHi := c.anyHi
  refuseReason := 0
  refuseOffset := 0
  k := 0
  xj := 0
  depthLim := min c.limMaxDepth maxDepthBound
  n := c.n
  readBase := if c.paddedBase then .win else .doc
  docPtr := c.docPtr
  winPtr := c.winPtr
  readPtr := if c.paddedBase then c.winPtr else c.docPtr
  error := ⟨.ok, .none, 0⟩
  identities := externalIdentities

/-- The construction inputs a state retains across re-initialization. -/
def reinitFrom (s : InitState) : Ctor where
  paddedBase := decide (s.readBase = .win)
  anyHi := s.anyHi
  limMaxDepth := s.depthLim
  n := s.n
  docPtr := s.docPtr
  winPtr := s.winPtr

/-- The recorded identity of a call site, by caller and pinned line. -/
def InitState.binding (s : InitState) (site : CallSite) : Option CallIdentity :=
  s.identities.find?
    (fun id => decide (id.caller = site.caller ∧ id.line = site.line))

theorem init_observables (c : Ctor) :
    (initOf c).count = 0 ∧ (initOf c).k = 0 ∧ (initOf c).xj = 0 ∧
    (initOf c).refuseReason = 0 ∧ (initOf c).refuseOffset = 0 ∧
    (initOf c).error = ⟨.ok, .none, 0⟩ ∧
    (initOf c).depthLim = min c.limMaxDepth maxDepthBound ∧
    (initOf c).n = c.n ∧
    (initOf c).readBase = (if c.paddedBase then .win else .doc) ∧
    (initOf c).anyHi = c.anyHi ∧
    (initOf c).identities = externalIdentities :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
#print axioms init_observables

theorem init_provenance (c : Ctor) :
    (initOf c).docPtr = c.docPtr ∧ (initOf c).winPtr = c.winPtr ∧
    ((initOf c).readPtr = c.docPtr ∨ (initOf c).readPtr = c.winPtr) := by
  obtain ⟨paddedBase, anyHi, limMaxDepth, n, docPtr, winPtr⟩ := c
  cases paddedBase <;> simp [initOf]
#print axioms init_provenance

theorem init_idempotent (c : Ctor) : initOf (reinitFrom (initOf c)) = initOf c := by
  obtain ⟨paddedBase, anyHi, limMaxDepth, n, docPtr, winPtr⟩ := c
  cases paddedBase <;>
    simp [initOf, reinitFrom, Nat.min_eq_left (Nat.min_le_right limMaxDepth maxDepthBound)]
#print axioms init_idempotent

theorem identity_constructed {c : Ctor} {site : CallSite} {id : CallIdentity}
    (h : pinnedBinding site = some id) : (initOf c).binding site = some id := by
  simpa [InitState.binding, pinnedBinding, initOf] using h
#print axioms identity_constructed

theorem identity_reinit_stable {s : InitState} {site : CallSite} {id : CallIdentity}
    (h : pinnedBinding site = some id) :
    (initOf (reinitFrom s)).binding site = some id := by
  simpa [InitState.binding, pinnedBinding, initOf] using h
#print axioms identity_reinit_stable

/-! ## Witness and negative control -/

private def witnessCtor : Ctor := ⟨false, false, 600, 4, ⟨0, 8, 0⟩, ⟨0, 16, 0⟩⟩

/-- Witness: the construction writes the pinned cells and selects the document
read base when `padded_base` is false. -/
example : (initOf witnessCtor).count = 0 ∧ (initOf witnessCtor).k = 0 ∧
    (initOf witnessCtor).xj = 0 ∧ (initOf witnessCtor).depthLim = 520 ∧
    (initOf witnessCtor).readBase = ReadBase.doc ∧
    (initOf witnessCtor).readPtr = ⟨0, 8, 0⟩ ∧
    (initOf witnessCtor).error = ⟨.ok, .none, 0⟩ := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  decide

/-- Witness: the padded configuration selects the window read base and the
window read pointer. -/
example :
    (initOf ⟨true, false, 600, 4, ⟨0, 8, 0⟩, ⟨0, 16, 0⟩⟩).readBase = ReadBase.win ∧
    (initOf ⟨true, false, 600, 4, ⟨0, 8, 0⟩, ⟨0, 16, 0⟩⟩).readPtr = ⟨0, 16, 0⟩ :=
  ⟨rfl, rfl⟩

/-- Witness: a recorded site's binding after construction is its pinned
identity (site 319, the first body-scan row). -/
example :
    (initOf witnessCtor).binding ⟨319, "walkBody", "llzig_body_scan"⟩ =
      some ⟨.bodyScan, 0, "walkBody", 319⟩ :=
  identity_constructed bodyScan_bindings.1

/-- Negative control: a state recording `count = 7` violates the construction's
first field law, so the conjunction is not degenerate. -/
example (c : Ctor) (h : (initOf c).count = 7) : False := by
  have h0 := (init_observables c).1
  omega

end Zjson.ParserProof.Provenance
