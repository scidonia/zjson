/-
Multiplicity-aware C3 release contracts.

`Py_DecRef` discharges one owned occurrence of its object argument, while the
C3 `decRef` post uses `Invocation.release`, which removes every owned
occurrence of the id; `decRefOne` is the one-occurrence version and
`c3_decRef_not_oneOccurrence` shows the old contract cannot express the
shipped step.  `PyBuffer_Release` names an active export token: its contract
and `bufferReleaseOne` require a matching export record for the scalar token
and post `Invocation.releaseBufferToken`, which removes one owned occurrence of
the first matching record's view object, leaves unrelated owned objects
unchanged, and filters every ledger record carrying the token.  Both contracts
require a unique-token ledger (`Invocation.tokensNodup`), and `BufferTokenProvenance`
proves exact single-record removal and uniqueness preservation.
-/
import Zjson.CPython.Multiplicity
import Zjson.CPython.Api
import Zjson.CPython.BufferProtocol

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.CPython

open LeanLLVM.JSON

/-- One occurrence helper: a list with at most one occurrence of `o` has the
same `removeFirstOwned` and `removeId` result. -/
theorem List.removeFirstOwned_eq_removeId_of_occurs_le_one {l : List ObjId} {o : ObjId}
    (h : l.occurs o ≤ 1) : l.removeFirstOwned o = List.removeId l o := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.removeFirstOwned]
      by_cases hao : a = o
      · rw [if_pos hao]
        have hrest0 : rest.occurs o = 0 := by
          rw [List.occurs_cons a rest o, if_pos hao] at h
          omega
        have hnot : o ∉ rest := by
          intro hm
          have hpos := List.occurs_pos_of_mem hm
          omega
        unfold List.removeId
        have hfalse : ¬ decide (a ≠ o) = true := by
          rw [decide_eq_true_eq]
          intro hne
          exact hne hao
        rw [List.filter_cons_of_neg (p := fun x => decide (x ≠ o)) hfalse]
        exact (List.filter_ne_eq_self_of_not_mem hnot).symm
      · rw [if_neg hao]
        have hrestle : rest.occurs o ≤ 1 := by
          rw [List.occurs_cons a rest o, if_neg hao] at h
          omega
        unfold List.removeId
        have htrue : decide (a ≠ o) = true := by
          rw [decide_eq_true_eq]
          exact hao
        rw [List.filter_cons_of_pos (p := fun x => decide (x ≠ o)) htrue]
        show a :: List.removeFirstOwned rest o = a :: List.removeId rest o
        exact congrArg (List.cons a) (ih hrestle)

/-- `Py_DecRef` discharging exactly one owned occurrence. -/
def decRefOne (E : Env) : Contract where
  shape := (decRef E).shape
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o)] => o ∈ s.owned ∧ o ∉ s.errRefs
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o)] => r = .null ∧ t = s.releaseOne o
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

/-- `PyBuffer_Release` selecting the first matching export record carrying the
scalar token under the unique-token ledger precondition and setting the post
state to `releaseBufferToken`, which removes one owned occurrence of that
record's view object and drops exactly that one matching ledger record. -/
def bufferReleaseOne (E : Env) : Contract where
  shape := (bufferRelease E).shape
  hyp := True
  pre := fun s a => match a with
    | [.num tokI] =>
        0 ≤ tokI ∧ s.tokensNodup ∧ ∃ b, lookupBufferToken s tokI.toNat = some b ∧
          b.viewObj ∈ s.owned ∧ b.viewObj ∉ s.errRefs
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num tokI] =>
        0 ≤ tokI ∧ ∃ b, lookupBufferToken s tokI.toNat = some b ∧
          b.viewObj ∈ s.owned ∧ b.viewObj ∉ s.errRefs ∧
          r = .null ∧ out = [] ∧ t = s.releaseBufferToken tokI.toNat
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

theorem bufferReleaseOne_post_exact {E : Env} {s : Invocation}
    {tok : Int} {r : ApiResult} {out : Args} {t : Invocation} :
    (bufferReleaseOne E).postOk s [.num tok] r out t ↔
      0 ≤ tok ∧ ∃ b, lookupBufferToken s tok.toNat = some b ∧
        b.viewObj ∈ s.owned ∧ b.viewObj ∉ s.errRefs ∧
        r = .null ∧ out = [] ∧ t = s.releaseBufferToken tok.toNat := by
  unfold bufferReleaseOne
  rfl

theorem decRefOne_post_multiSafe {S : Singletons} {E : Env} {s : Invocation}
    {o : ObjId} {r : ApiResult} {out : Args} {t : Invocation}
    (hsafe : Invocation.MultiSafe S s)
    (hpre : (decRefOne E).pre s [.obj (some o)])
    (hpost : (decRefOne E).postOk s [.obj (some o)] r out t) :
    Invocation.MultiSafe S t ∧ t = s.releaseOne o ∧
      t.owned.occurs o = s.owned.occurs o - 1 := by
  have hpre' : o ∈ s.owned ∧ o ∉ s.errRefs := by
    simpa [decRefOne] using hpre
  have hpost' : r = .null ∧ t = s.releaseOne o := by
    simpa [decRefOne] using hpost
  rcases hpre' with ⟨hown, herr⟩
  rcases hpost' with ⟨_, ht⟩
  subst ht
  refine ⟨Invocation.releaseOne_multiSafe hsafe hown herr, rfl, ?_⟩
  have hm := Invocation.multiplicity_releaseOne (s := s) (o := o) hown
  simpa [Invocation.multiplicity, List.occurs] using hm

theorem bufferReleaseOne_post_multiSafe {S : Singletons} {E : Env} {s : Invocation}
    {tok : Int} {r : ApiResult} {out : Args} {t : Invocation}
    (hsafe : Invocation.MultiSafe S s)
    (hpost : (bufferReleaseOne E).postOk s [.num tok] r out t) :
    Invocation.MultiSafe S t ∧
      ∃ b, lookupBufferToken s tok.toNat = some b ∧
        b.viewObj ∈ s.owned ∧ b.viewObj ∉ s.errRefs ∧
        t = s.releaseBufferToken tok.toNat ∧
        t.owned.occurs b.viewObj = s.owned.occurs b.viewObj - 1 := by
  have hpost' : 0 ≤ tok ∧ ∃ b, lookupBufferToken s tok.toNat = some b ∧
      b.viewObj ∈ s.owned ∧ b.viewObj ∉ s.errRefs ∧
      r = .null ∧ out = [] ∧ t = s.releaseBufferToken tok.toNat := by
    simpa [bufferReleaseOne] using hpost
  obtain ⟨-, b, htok, hown, herr, -, -, ht⟩ := hpost'
  refine ⟨?_, b, htok, hown, herr, ht, ?_⟩
  · rw [ht]
    exact releaseBufferToken_multiSafe hsafe htok hown herr
  · rw [ht, releaseBufferToken_owned htok]
    exact List.occurs_removeFirstOwned hown

theorem decRefOne_eq_decRef_of_nodup {E : Env} {s : Invocation}
    (hnd : s.owned.Nodup) :
    ∀ a r out t, (decRefOne E).postOk s a r out t ↔ (decRef E).postOk s a r out t := by
  intro a r out t
  cases a with
  | nil => simp [decRefOne, decRef]
  | cons a1 rest =>
      cases rest with
      | cons a2 rest2 => simp [decRefOne, decRef]
      | nil =>
          cases a1 with
          | num n => simp [decRefOne, decRef]
          | obj oo =>
              cases oo with
              | none => simp [decRefOne, decRef]
              | some o =>
                  simp only [decRefOne, decRef]
                  rw [Invocation.releaseOne_eq_release_of_nodup hnd]

theorem c3_decRef_not_oneOccurrence (E : Env) :
    ∃ s : Invocation, ∃ k : ObjId, (decRef E).pre s [.obj (some k)] ∧
      ¬ (decRef E).postOk s [.obj (some k)] .null [] (s.releaseOne k) := by
  let s : Invocation := { heap := [], owned := [0, 0], borrowed := [], err := none }
  refine ⟨s, 0, ?_, ?_⟩
  · show (0 : ObjId) ∈ s.owned ∧ (0 : ObjId) ∉ s.errRefs
    exact ⟨by simp [s], by simp [s, Invocation.errRefs]⟩
  · intro h
    have hrel : s.releaseOne 0 = s.release 0 := by
      unfold decRef at h
      exact h.2
    have hown := congrArg Invocation.owned hrel
    simp [s, Invocation.releaseOne, Invocation.release, List.removeFirstOwned,
      List.removeId] at hown

/-- The strengthened `PyBuffer_Release` post moves to `releaseBufferToken` and
discharges one owned occurrence of the first matching record's view object,
leaving every other owned id's occurrence count unchanged.  Under the
unique-token contract precondition, `BufferTokenProvenance` proves the ledger
filter drops exactly that one matching record. -/
theorem bufferRelease_token_oneOccurrence {E : Env} {s : Invocation}
    {tok : Int} {b : BufferExport}
    (hnonneg : 0 ≤ tok) (hnd : s.tokensNodup)
    (htok : lookupBufferToken s tok.toNat = some b)
    (hown : b.viewObj ∈ s.owned) (herr : b.viewObj ∉ s.errRefs) :
    (bufferReleaseOne E).pre s [.num tok] ∧
      ∀ r out t, (bufferReleaseOne E).postOk s [.num tok] r out t →
        r = .null ∧ out = [] ∧ t = s.releaseBufferToken tok.toNat ∧
          (s.releaseBufferToken tok.toNat).buffers =
            s.buffers.filter (fun x => decide (x.token ≠ tok.toNat)) ∧
          (s.releaseBufferToken tok.toNat).owned =
            s.owned.removeFirstOwned b.viewObj ∧
          (s.releaseBufferToken tok.toNat).owned.occurs b.viewObj =
            s.owned.occurs b.viewObj - 1 ∧
          ∀ o, o ≠ b.viewObj →
            (s.releaseBufferToken tok.toNat).owned.occurs o = s.owned.occurs o := by
  refine ⟨?_, ?_⟩
  · unfold bufferReleaseOne
    exact ⟨hnonneg, hnd, b, htok, hown, herr⟩
  · intro r out t hpost
    have hpost' : 0 ≤ tok ∧ ∃ b', lookupBufferToken s tok.toNat = some b' ∧
        b'.viewObj ∈ s.owned ∧ b'.viewObj ∉ s.errRefs ∧
        r = .null ∧ out = [] ∧ t = s.releaseBufferToken tok.toNat := by
      simpa [bufferReleaseOne] using hpost
    obtain ⟨-, b', htok', hown', herr', hr, hout, ht⟩ := hpost'
    have hb' : b' = b := by
      have h := htok'
      rw [htok] at h
      exact (Option.some.inj h).symm
    subst hb'
    have hex := releaseBufferToken_removes_matching htok hown
    refine ⟨hr, hout, ht, hex.1, hex.2.2.1, hex.2.2.2.1, hex.2.2.2.2⟩

end Zjson.CPython
