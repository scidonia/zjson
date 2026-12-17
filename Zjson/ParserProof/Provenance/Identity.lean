/-
# Extern-call identity and envelope soundness

Each recorded extern call is named by its extern enumerator, its per-kind slot,
its caller phase, and its pinned line. The five externs are recorded at nine
sites (`Core/Inventory.lean:358`; the site records are
`Consume/Sites.lean:35,58,80,106,136`), and an `ExternId`-only key is exhibited
conflating the three body-scan rows, so the envelope is keyed by the full
identity.

Anchors: `walk.zig:308,319,347,366,373,391,707,735,744` (recorded call lines),
`Zjson/ParserProof/Core/Inventory.lean:116-122` (`CallSite`), `:358`
(`callSites`), `Zjson/Externs/Contracts.lean:400` (`Assumed`), `:425`
(`ExternalAssumptions`).
-/
import Zjson.ParserProof.Core.Inventory
import Zjson.Externs.Contracts

set_option autoImplicit false

namespace Zjson.ParserProof.Provenance

open Zjson.ParserProof.Core
open Zjson.Externs

/-- A recorded extern call: the extern enumerator, the per-kind slot, the caller
phase, and the pinned line. -/
structure CallIdentity where
  ext : ExternId
  slot : Nat
  caller : String
  line : Nat
deriving DecidableEq, Repr

/-- The pinned callee name of an extern enumerator. -/
def CallIdentity.symbol (id : CallIdentity) : String :=
  match id.ext with
  | .stringBody => "llzig_string_body"
  | .gapRecover => "llzig_gap_recover"
  | .bodyScan => "llzig_body_scan"
  | .sourceOffset => "llzig_source_offset"
  | .validateBody => "llzig_validate_body"

/-- The nine recorded extern-call identities. -/
def externalIdentities : List CallIdentity :=
  [ ⟨.validateBody, 0, "walkBody", 308⟩
  , ⟨.bodyScan, 0, "walkBody", 319⟩
  , ⟨.bodyScan, 1, "walkBody", 366⟩
  , ⟨.bodyScan, 2, "walkBody", 391⟩
  , ⟨.stringBody, 0, "walkBody", 347⟩
  , ⟨.sourceOffset, 0, "walkBody", 373⟩
  , ⟨.gapRecover, 0, "scalarAt", 707⟩
  , ⟨.gapRecover, 1, "scalarAt", 735⟩
  , ⟨.gapRecover, 2, "scalarAt", 744⟩ ]

/-- The recorded call sites the identity table names. -/
def identitySites : List CallSite :=
  externalIdentities.map (fun id => ⟨id.line, id.caller, id.symbol⟩)

theorem identities_length : externalIdentities.length = 9 := rfl
#print axioms identities_length

theorem identities_pairwise_distinct : externalIdentities.Nodup := by
  decide
#print axioms identities_pairwise_distinct

theorem identitySites_all :
    identitySites.all (fun s => decide (s ∈ callSites)) = true := by
  decide
#print axioms identitySites_all

theorem identitySites_mem {s : CallSite} (hs : s ∈ identitySites) : s ∈ callSites := by
  have hall := identitySites_all
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall s hs)
#print axioms identitySites_mem

theorem identities_slots_bodyScan :
    (externalIdentities.filter (fun id => decide (id.ext = .bodyScan))).map (·.slot) =
      [0, 1, 2] := by
  decide
#print axioms identities_slots_bodyScan

theorem identities_slots_gapRecover :
    (externalIdentities.filter (fun id => decide (id.ext = .gapRecover))).map (·.slot) =
      [0, 1, 2] := by
  decide
#print axioms identities_slots_gapRecover

/-- The extern assumption an identity selects. -/
def CallIdentity.assumed (id : CallIdentity) (h : ExternalAssumptions) : Prop :=
  match id.ext with
  | .stringBody => Assumed stringBodyContract
  | .gapRecover => Assumed gapRecoverContract
  | .bodyScan => Assumed bodyScanContract
  | .sourceOffset => Assumed sourceOffsetContract
  | .validateBody => Assumed validateBodyContract

theorem assumed_of_bundle (h : ExternalAssumptions) (id : CallIdentity) :
    id.assumed h := by
  obtain ⟨ext, slot, caller, line⟩ := id
  cases ext
  · exact h.stringBody
  · exact h.gapRecover
  · exact h.bodyScan
  · exact h.sourceOffset
  · exact h.validateBody
#print axioms assumed_of_bundle

/-- The recorded identity of a call site, by caller and pinned line. -/
def pinnedBinding (site : CallSite) : Option CallIdentity :=
  externalIdentities.find?
    (fun id => decide (id.caller = site.caller ∧ id.line = site.line))

/-- One identity's extern assumption, as an envelope. -/
structure Envelope (h : ExternalAssumptions) where
  id : CallIdentity
  holds : id.assumed h

/-- An envelope justifies a site when the site's pinned binding is its identity. -/
def Envelope.justifies {h : ExternalAssumptions} (e : Envelope h) (site : CallSite) : Prop :=
  pinnedBinding site = some e.id

theorem Envelope.sound {h : ExternalAssumptions} {e : Envelope h} {site : CallSite}
    {id : CallIdentity} (hlook : pinnedBinding site = some id)
    (hjust : e.justifies site) : e.id = id := by
  have hjust' : pinnedBinding site = some e.id := hjust
  rw [hlook] at hjust'
  exact (Option.some.inj hjust').symm
#print axioms Envelope.sound

theorem no_forge {h : ExternalAssumptions} {e : Envelope h} {a b : CallSite}
    {ia ib : CallIdentity} (ha : pinnedBinding a = some ia)
    (hb : pinnedBinding b = some ib) (hne : ia ≠ ib) :
    ¬ (e.justifies a ∧ e.justifies b) := by
  intro h
  obtain ⟨hja, hjb⟩ := h
  have h1 : e.id = ia := Envelope.sound ha hja
  have h2 : e.id = ib := Envelope.sound hb hjb
  exact hne (h1.symm.trans h2)
#print axioms no_forge

theorem bodyScan_bindings :
    pinnedBinding ⟨319, "walkBody", "llzig_body_scan"⟩ =
      some ⟨.bodyScan, 0, "walkBody", 319⟩ ∧
    pinnedBinding ⟨366, "walkBody", "llzig_body_scan"⟩ =
      some ⟨.bodyScan, 1, "walkBody", 366⟩ := by
  decide
#print axioms bodyScan_bindings

theorem bodyScan_identities_differ :
    pinnedBinding ⟨319, "walkBody", "llzig_body_scan"⟩ ≠
      pinnedBinding ⟨366, "walkBody", "llzig_body_scan"⟩ := by
  decide
#print axioms bodyScan_identities_differ

/-- The extern a recorded callee name denotes. -/
def externOfCallee (s : String) : ExternId :=
  if s = "llzig_string_body" then .stringBody
  else if s = "llzig_gap_recover" then .gapRecover
  else if s = "llzig_body_scan" then .bodyScan
  else if s = "llzig_source_offset" then .sourceOffset
  else .validateBody

/-- The `ExternId`-only envelope: the naive key the identity refines. -/
structure NaiveEnvelope where
  ext : ExternId

/-- A naive envelope justifies any site whose callee denotes its extern. -/
def NaiveEnvelope.justifies (e : NaiveEnvelope) (site : CallSite) : Prop :=
  e.ext = externOfCallee site.callee

theorem naive_key_forgeable :
    ∃ (e : NaiveEnvelope) (a b : CallSite),
      a ∈ callSites ∧ b ∈ callSites ∧ a ≠ b ∧ e.justifies a ∧ e.justifies b := by
  refine ⟨⟨.bodyScan⟩, ⟨319, "walkBody", "llzig_body_scan"⟩,
    ⟨366, "walkBody", "llzig_body_scan"⟩, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · show ExternId.bodyScan = externOfCallee "llzig_body_scan"
    decide
  · show ExternId.bodyScan = externOfCallee "llzig_body_scan"
    decide
#print axioms naive_key_forgeable

/-! ## Witnesses and negative controls -/

/-- Witness: one envelope carries the bundle's body-scan assumption. -/
example (h : ExternalAssumptions) :
    (Envelope.mk (h := h) (id := ⟨.bodyScan, 0, "walkBody", 319⟩)
      (holds := h.bodyScan)).id =
      ⟨.bodyScan, 0, "walkBody", 319⟩ := rfl

/-- Witness: the nine-row table has length nine. -/
example : externalIdentities.length = 9 := identities_length

/-- Witness: the three body-scan slots are enumerated. -/
example :
    (externalIdentities.filter (fun id => decide (id.ext = .bodyScan))).map (·.slot) =
      [0, 1, 2] := identities_slots_bodyScan

/-- Witness: the three gap-recovery slots are enumerated. -/
example :
    (externalIdentities.filter (fun id => decide (id.ext = .gapRecover))).map (·.slot) =
      [0, 1, 2] := identities_slots_gapRecover

/-- Negative control for `Nodup`: a duplicated identity row is not distinct. -/
example : ¬ ([⟨.bodyScan, 0, "walkBody", 319⟩, ⟨.bodyScan, 0, "walkBody", 319⟩] :
    List CallIdentity).Nodup := by
  simp [List.nodup_cons]

end Zjson.ParserProof.Provenance
