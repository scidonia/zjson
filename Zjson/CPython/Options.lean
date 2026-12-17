/-
Options and adapter semantics over the C5 Python object graph (`PyJson`).

This module fixes the `dumps` flag record and its bit reader (reusing
`Zjson.Python.Dumps.Options`), the refusal vocabulary the adapters share,
the duplicate-key and key-sort policies on a JSON object's member list, the
strict-integer bound, the indent/newline layout relation over an abstract
renderer, the date/time/UUID text, the non-string key text and eligibility
rules, the tagged adapter graph and its ranking, the fuel-indexed denotation
with its adapters, the dispatch precedence and the default-callback chain, the
snapshot-stability relation, and the NaN/Inf and `.other` exclusions.

The concrete float renderer and the concrete layout renderer are interfaces
(`FloatKeyText`, `LayoutRenderer`) whose realizations are E2/D1's; nothing here
unfolds either.  Every definition is total and the theorems are statements over
the graph, not refinements of the shipped Zig writer (D3's obligation).
-/
import Zjson.CPython.PyJson
import Zjson.Python.Dumps

set_option autoImplicit false

namespace Zjson.CPython

open LeanLLVM.JSON
open ByteString

/-! ### O1 — The option record, its bit reader and the shared refusal set -/

/-- The shipped `dumps` flag record, reused from the pure encoder model. -/
abbrev DumpsOptions := Zjson.Python.Dumps.Options

/-- `OPT_INDENT_2`: bit 0. -/
def optIndent2 : Nat := 1

/-- `OPT_NON_STR_KEYS`: bit 2. -/
def optNonStrKeys : Nat := 4

/-- `OPT_SORT_KEYS`: bit 5. -/
def optSortKeys : Nat := 32

/-- `OPT_STRICT_INTEGER`: bit 6. -/
def optStrictInteger : Nat := 64

/-- `OPT_APPEND_NEWLINE`: bit 10. -/
def optAppendNewline : Nat := 1024

/-- The refusal vocabulary the adapters share: the shipped `EncodeError`
constructors C6 uses, plus the adapter's own `timeTzinfoSet` and
`defaultRecursionLimit`. -/
inductive AdapterError where
  | nonStringKey (typeName : String)
  | nonStringKeyType
  | nonFiniteFloat
  | strictInteger
  | timeTzinfoSet
  | defaultRecursionLimit
  | circularReference
  | unsupportedType (typeName : String)
deriving DecidableEq, Repr

/-- The reader consults exactly the five `OPT_*` masks, so two bit words that
agree on bits 0, 2, 5, 6 and 10 read the same record. -/
theorem ofBits_ext (b₁ b₂ : Nat)
    (h0 : b₁.testBit 0 = b₂.testBit 0)
    (h2 : b₁.testBit 2 = b₂.testBit 2)
    (h5 : b₁.testBit 5 = b₂.testBit 5)
    (h6 : b₁.testBit 6 = b₂.testBit 6)
    (h10 : b₁.testBit 10 = b₂.testBit 10) :
    Zjson.Python.Dumps.Options.ofBits b₁ =
      Zjson.Python.Dumps.Options.ofBits b₂ := by
  simp only [Zjson.Python.Dumps.Options.ofBits, h0, h2, h5, h6, h10]

/-! ### O2 — Duplicate-key policy: first position, last value -/

/-- Replace the value of key `k` in place, or append the pair when absent. -/
def objectSet : List (List Nat × Value) → List Nat → Value →
    List (List Nat × Value)
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v =>
      if k' = k then (k, v) :: rest else (k', v') :: objectSet rest k v

/-- The shipped policy: first insertion position, last value. -/
def objectNormalizeLast (ms : List (List Nat × Value)) :
    List (List Nat × Value) :=
  ms.foldl (fun acc p => objectSet acc p.1 p.2) []

/-- The explicit alternative policy: first insertion position, first value. -/
def objectNormalizeFirst : List (List Nat × Value) → List (List Nat × Value)
  | [] => []
  | p :: rest => p :: objectNormalizeFirst (rest.filter (fun q => q.1 ≠ p.1))
termination_by ms => ms.length
decreasing_by
  rw [List.length_unattach]
  have h := List.length_filter_le
    (fun x : {x // x ∈ rest} => decide (x.val.fst ≠ p.fst)) rest.attach
  simpa [List.length_attach] using Nat.lt_succ_of_le h

/-- The load-side duplicate-key policy.  The shipped reader keeps the first
insertion position and the last decoded value; the alternative keeps the first
value. -/
inductive DuplicatePolicy where
  | keepFirst
  | keepLast
deriving DecidableEq, Repr

/-- The load-side option vocabulary.  Duplicate-key handling is the only
load-side option the shipped surface exposes. -/
structure LoadsOptions where
  duplicate : DuplicatePolicy := .keepLast

/-- The shipped load policy. -/
def LoadsOptions.shipped : LoadsOptions := {}

/-- Apply the selected duplicate-key policy to decoded object members. -/
def LoadsOptions.normalize (o : LoadsOptions) :
    List (List Nat × Value) → List (List Nat × Value) :=
  match o.duplicate with
  | .keepFirst => objectNormalizeFirst
  | .keepLast => objectNormalizeLast

/-- The shipped policy is exactly the first-position/last-value normalizer. -/
theorem LoadsOptions.shipped_normalize (ms : List (List Nat × Value)) :
    LoadsOptions.shipped.normalize ms = objectNormalizeLast ms := rfl

/-- Filtering a `Nodup` list by a comparison with an absent element is the
identity. -/
private theorem filter_ne_eq_self {a : List Nat} {as : List (List Nat)}
    (h : a ∉ as) : as.filter (fun b => !b == a) = as := by
  rw [List.filter_eq_self]
  intro b hb
  have hne : b ≠ a := fun he => h (he ▸ hb)
  have hba : (b == a) = false := by
    simp [hne]
  simp [hba]

/-- `eraseDups` of a `Nodup` list is the list itself. -/
private theorem eraseDups_eq_self {l : List (List Nat)} (h : l.Nodup) :
    l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      rw [List.eraseDups_cons]
      have ha : a ∉ as := (List.nodup_cons.mp h).1
      have hnodup : as.Nodup := (List.nodup_cons.mp h).2
      rw [filter_ne_eq_self ha, ih hnodup]

/-- The key list is unchanged when the key is already present. -/
private theorem objectSet_keys_mem {acc : List (List Nat × Value)}
    {k : List Nat} {v : Value} (h : k ∈ acc.map Prod.fst) :
    (objectSet acc k v).map Prod.fst = acc.map Prod.fst := by
  induction acc with
  | nil => simp at h
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      simp only [objectSet]
      by_cases hk : k' = k
      · rw [ite_eq_left hk, hk]
        rfl
      · rw [ite_eq_right hk]
        have hmem : k ∈ rest.map Prod.fst := by
          rcases List.mem_cons.mp h with he | hmem
          · exact absurd he.symm hk
          · exact hmem
        simp only [List.map_cons]
        rw [ih hmem]

/-- The key list gains the key exactly when the key is absent. -/
private theorem objectSet_keys_not_mem {acc : List (List Nat × Value)}
    {k : List Nat} {v : Value} (h : k ∉ acc.map Prod.fst) :
    (objectSet acc k v).map Prod.fst = acc.map Prod.fst ++ [k] := by
  induction acc with
  | nil => simp [objectSet]
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      simp only [objectSet]
      by_cases hk : k' = k
      · exfalso
        exact h (by
          show k ∈ k' :: rest.map Prod.fst
          exact List.mem_cons.mpr (Or.inl hk.symm))
      · rw [ite_eq_right hk]
        have hrest : k ∉ rest.map Prod.fst := fun hmem =>
          h (by
            show k ∈ k' :: rest.map Prod.fst
            exact List.mem_cons.mpr (Or.inr hmem))
        simp only [List.map_cons]
        rw [ih hrest]
        rfl

/-- A key already present keeps the accumulator's key list. -/
private theorem eraseDups_insert_mem {acc ks : List (List Nat)} {k : List Nat}
    (hacc : acc.Nodup) (hmem : k ∈ acc) :
    (acc ++ (k :: ks)).eraseDups = (acc ++ ks).eraseDups := by
  rw [List.eraseDups_append, List.eraseDups_append, eraseDups_eq_self hacc]
  rw [List.cons_removeAll]
  simp [hmem]

/-- The fold's key list is the `eraseDups` of the accumulator's and the input's
key lists. -/
private theorem fold_keys (ms : List (List Nat × Value))
    (acc : List (List Nat × Value)) (hacc : (acc.map Prod.fst).Nodup) :
    (ms.foldl (fun acc p => objectSet acc p.1 p.2) acc).map Prod.fst =
      ((acc.map Prod.fst) ++ (ms.map Prod.fst)).eraseDups := by
  induction ms generalizing acc with
  | nil => simp [eraseDups_eq_self hacc]
  | cons p ps ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.foldl]
      by_cases hmem : k ∈ acc.map Prod.fst
      · have hkeys : (objectSet acc k v).map Prod.fst = acc.map Prod.fst :=
          objectSet_keys_mem hmem
        have hnodup : ((objectSet acc k v).map Prod.fst).Nodup := by
          rw [hkeys]; exact hacc
        rw [ih (objectSet acc k v) hnodup, hkeys]
        simp only [List.map_cons]
        exact (eraseDups_insert_mem hacc hmem).symm
      · have hkeys : (objectSet acc k v).map Prod.fst = acc.map Prod.fst ++ [k] :=
          objectSet_keys_not_mem hmem
        have hnodup : ((objectSet acc k v).map Prod.fst).Nodup := by
          rw [hkeys]
          refine List.nodup_append.mpr ⟨hacc, by simp, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb
          exact hmem (hab ▸ ha)
        rw [ih (objectSet acc k v) hnodup, hkeys]
        simp only [List.map_cons]
        simp [List.append_assoc]

/-- The fold keeps the accumulator's key list `Nodup`. -/
private theorem fold_keys_nodup (ms : List (List Nat × Value))
    (acc : List (List Nat × Value)) (hacc : (acc.map Prod.fst).Nodup) :
    ((ms.foldl (fun acc p => objectSet acc p.1 p.2) acc).map Prod.fst).Nodup := by
  induction ms generalizing acc with
  | nil => simpa using hacc
  | cons p ps ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.foldl]
      by_cases hmem : k ∈ acc.map Prod.fst
      · have hkeys : (objectSet acc k v).map Prod.fst = acc.map Prod.fst :=
          objectSet_keys_mem hmem
        exact ih (objectSet acc k v) (by rw [hkeys]; exact hacc)
      · have hkeys : (objectSet acc k v).map Prod.fst = acc.map Prod.fst ++ [k] :=
          objectSet_keys_not_mem hmem
        have hnodup : ((objectSet acc k v).map Prod.fst).Nodup := by
          rw [hkeys]
          refine List.nodup_append.mpr ⟨hacc, by simp, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb
          exact hmem (hab ▸ ha)
        exact ih (objectSet acc k v) hnodup

/-- An absent key is appended by `objectSet`. -/
private theorem objectSet_absent :
    ∀ (acc : List (List Nat × Value)) {k : List Nat} {v : Value},
      k ∉ acc.map Prod.fst → objectSet acc k v = acc ++ [(k, v)]
  | [], k, v, _ => by simp [objectSet]
  | (k', v') :: rest, k, v, h => by
      by_cases hk : k' = k
      · exfalso
        exact h (by
          show k ∈ k' :: rest.map Prod.fst
          exact List.mem_cons.mpr (Or.inl hk.symm))
      · have hrest : k ∉ rest.map Prod.fst := fun hmem =>
          h (by
            show k ∈ k' :: rest.map Prod.fst
            exact List.mem_cons.mpr (Or.inr hmem))
        simp only [objectSet]
        rw [ite_eq_right hk, objectSet_absent rest hrest]
        simp

/-- Folding over a list whose keys are disjoint from the accumulator's appends
the whole list. -/
private theorem fold_append :
    ∀ (ps acc : List (List Nat × Value)),
      (acc.map Prod.fst).Nodup → (ps.map Prod.fst).Nodup →
      (∀ k ∈ acc.map Prod.fst, k ∉ ps.map Prod.fst) →
      ps.foldl (fun acc p => objectSet acc p.1 p.2) acc = acc ++ ps
  | [], acc, _, _, _ => by simp
  | p :: ps, acc, hacc, hps, hdisj => by
      obtain ⟨k, v⟩ := p
      simp only [List.foldl]
      have hps' : (ps.map Prod.fst).Nodup := (List.nodup_cons.mp hps).2
      have hknot : k ∉ ps.map Prod.fst := (List.nodup_cons.mp hps).1
      have hkacc : k ∉ acc.map Prod.fst := fun hk =>
        hdisj k hk (by
          show k ∈ k :: ps.map Prod.fst
          exact List.mem_cons.mpr (Or.inl rfl))
      rw [objectSet_absent acc hkacc]
      have hacc' : ((acc ++ [(k, v)]).map Prod.fst).Nodup := by
        rw [List.map_append]
        rw [show ([(k, v)].map Prod.fst) = [k] from rfl]
        refine List.nodup_append.mpr ⟨hacc, by simp, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        subst hb
        exact hkacc (hab ▸ ha)
      have hdisj' : ∀ a ∈ (acc ++ [(k, v)]).map Prod.fst,
          a ∉ ps.map Prod.fst := by
        intro a ha
        rw [List.map_append] at ha
        rw [show ([(k, v)].map Prod.fst) = [k] from rfl] at ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact fun hmem => hdisj a h1 (List.mem_cons_of_mem _ hmem)
        · rw [List.mem_singleton] at h2
          subst h2
          exact hknot
      rw [fold_append ps (acc ++ [(k, v)]) hacc' hps' hdisj']
      simp [List.append_assoc]

/-- Every member of the normalized object is a member of the input. -/
private theorem objectSet_mem {acc : List (List Nat × Value)} {k : List Nat}
    {v : Value} {z : List Nat × Value} (h : z ∈ objectSet acc k v) :
    z = (k, v) ∨ z ∈ acc := by
  induction acc with
  | nil =>
      simp only [objectSet] at h
      exact Or.inl (by simpa using h)
  | cons p rest ih =>
      obtain ⟨k', v'⟩ := p
      simp only [objectSet] at h
      by_cases hk : k' = k
      · rw [ite_eq_left hk] at h
        rcases List.mem_cons.mp h with he | hrest
        · exact Or.inl he
        · exact Or.inr (List.mem_cons_of_mem _ hrest)
      · rw [ite_eq_right hk] at h
        rcases List.mem_cons.mp h with he | hmem
        · exact Or.inr (List.mem_cons.mpr (Or.inl he))
        · rcases ih hmem with he | hacc
          · exact Or.inl he
          · exact Or.inr (List.mem_cons_of_mem _ hacc)

/-- Membership in the fold. -/
private theorem fold_mem :
    ∀ (ms acc : List (List Nat × Value)) {z : List Nat × Value},
      z ∈ ms.foldl (fun acc p => objectSet acc p.1 p.2) acc → z ∈ acc ∨ z ∈ ms
  | [], acc, z, h => Or.inl h
  | p :: ps, acc, z, h => by
      simp only [List.foldl] at h
      rcases fold_mem ps (objectSet acc p.1 p.2) h with h1 | h2
      · rcases objectSet_mem h1 with rfl | h3
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h3
      · exact Or.inr (List.mem_cons_of_mem p h2)

/-- Every member of an encodable member list has an allowed key and an
encodable value. -/
private theorem membersEncodable_mem {ms : List (List Nat × Value)}
    {z : List Nat × Value} (h : Zjson.JsonCodec.membersEncodable ms)
    (hz : z ∈ ms) :
    (∀ c ∈ z.1, CharAllowed c) ∧ Zjson.JsonCodec.Encodable z.2 := by
  induction ms with
  | nil => cases hz
  | cons p ps ih =>
      obtain ⟨k, v⟩ := p
      rw [Zjson.JsonCodec.membersEncodable] at h
      rcases h with ⟨h1, h2⟩
      rcases h2 with ⟨h2, h3⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨h1, h2⟩
      · exact ih h3 hz'

/-- A member list all of whose members are allowed is encodable. -/
private theorem membersEncodable_of_forall {L : List (List Nat × Value)}
    (h : ∀ z ∈ L,
      (∀ c ∈ z.1, CharAllowed c) ∧ Zjson.JsonCodec.Encodable z.2) :
    Zjson.JsonCodec.membersEncodable L := by
  induction L with
  | nil => simp [Zjson.JsonCodec.membersEncodable]
  | cons z zs ih =>
      rw [Zjson.JsonCodec.membersEncodable]
      refine ⟨(h z (by simp)).1, ?_⟩
      exact ⟨(h z (by simp)).2, ih (fun w hw => h w (by simp [hw]))⟩

/-- The normalized key list is the input's first occurrences. -/
theorem objectNormalizeLast_keys (ms : List (List Nat × Value)) :
    (objectNormalizeLast ms).map Prod.fst = (ms.map Prod.fst).eraseDups := by
  simpa [objectNormalizeLast] using fold_keys ms [] (by simp)

/-- The normalized object has no duplicate key. -/
theorem objectNormalizeLast_keys_nodup (ms : List (List Nat × Value)) :
    ((objectNormalizeLast ms).map Prod.fst).Nodup := by
  simpa [objectNormalizeLast] using fold_keys_nodup ms [] (by simp)

/-- Normalization is idempotent. -/
theorem objectNormalizeLast_idempotent (ms : List (List Nat × Value)) :
    objectNormalizeLast (objectNormalizeLast ms) = objectNormalizeLast ms := by
  have hnodup : ((objectNormalizeLast ms).map Prod.fst).Nodup :=
    objectNormalizeLast_keys_nodup ms
  have h := fold_append (objectNormalizeLast ms) [] (by simp) hnodup (by
    intro k hk
    simp at hk)
  simpa [objectNormalizeLast] using h

/-- Normalization preserves encodability of the object. -/
theorem objectNormalizeLast_encodable {ms : List (List Nat × Value)}
    (h : Zjson.JsonCodec.Encodable (.object ms)) :
    Zjson.JsonCodec.Encodable (.object (objectNormalizeLast ms)) := by
  show Zjson.JsonCodec.membersEncodable (objectNormalizeLast ms)
  apply membersEncodable_of_forall
  intro z hz
  rcases fold_mem ms [] hz with h0 | h0
  · cases h0
  · exact membersEncodable_mem h h0

/-! ### O3 — Key code-point order and the sorted permutation -/

/-- Lexicographic order on a key's code-point list. -/
inductive KeyLt : List Nat → List Nat → Prop where
  | nil {b : Nat} {bs : List Nat} : KeyLt [] (b :: bs)
  | head {a b : Nat} {as bs : List Nat} (h : a < b) :
      KeyLt (a :: as) (b :: bs)
  | tail {a : Nat} {as bs : List Nat} (h : KeyLt as bs) :
      KeyLt (a :: as) (a :: bs)

/-- The Boolean comparator for `KeyLt`. -/
def keyLtB : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true else if b < a then false else keyLtB as bs

/-- The members are pairwise in key order (non-strict: a stable sort keeps equal
keys, so a later key may equal an earlier one but never precede it). -/
def membersSorted (ms : List (List Nat × Value)) : Prop :=
  ms.Pairwise (fun p q => ¬ KeyLt q.1 p.1)

/-- `ms'` is a sorted permutation of `ms`. -/
def sortedPermutation (ms ms' : List (List Nat × Value)) : Prop :=
  ms'.Perm ms ∧ membersSorted ms'

/-- Insert a member into a key-ordered list. -/
def insertMember (p : List Nat × Value) :
    List (List Nat × Value) → List (List Nat × Value)
  | [] => [p]
  | q :: qs =>
      if keyLtB p.1 q.1 then p :: q :: qs else q :: insertMember p qs

/-- Insertion sort on the key order. -/
def sortMembers : List (List Nat × Value) → List (List Nat × Value)
  | [] => []
  | p :: ps => insertMember p (sortMembers ps)

/-- `KeyLt` is irreflexive. -/
private theorem KeyLt.irrefl : ∀ a : List Nat, ¬ KeyLt a a
  | [], h => by cases h
  | _ :: as, h => by
      cases h with
      | head hlt => exact Nat.lt_irrefl _ hlt
      | tail h => exact KeyLt.irrefl as h

/-- `KeyLt` is transitive. -/
private theorem KeyLt.trans : ∀ {a b c : List Nat},
    KeyLt a b → KeyLt b c → KeyLt a c := by
  intro a b c h1
  induction h1 generalizing c with
  | nil => intro h2; cases h2 with
    | head _ => exact KeyLt.nil
    | tail _ => exact KeyLt.nil
  | head hlt => intro h2; cases h2 with
    | head hlt' => exact KeyLt.head (Nat.lt_trans hlt hlt')
    | tail _ => exact KeyLt.head hlt
  | tail _ ih => intro h2; cases h2 with
    | head hlt' => exact KeyLt.head hlt'
    | tail h' => exact KeyLt.tail (ih h')

/-- Strict order excludes the reverse. -/
private theorem keyLt_not_of_keyLt {a b : List Nat} (h : KeyLt a b) :
    ¬ KeyLt b a :=
  fun hba => KeyLt.irrefl a (KeyLt.trans h hba)

/-- A strict comparison between `a` and `b` excludes `z < a` when `z < b` is
excluded. -/
private theorem not_keyLt_of_trans {a b z : List Nat}
    (hab : KeyLt a b) (hzb : ¬ KeyLt z b) : ¬ KeyLt z a :=
  fun hza => hzb (KeyLt.trans hza hab)

/-- The comparator reflects `KeyLt`. -/
theorem keyLtB_iff (a b : List Nat) : keyLtB a b = true ↔ KeyLt a b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil =>
          constructor
          · intro h; cases h
          · intro h; cases h
      | cons b bs =>
          constructor
          · intro _; exact KeyLt.nil
          · intro _; rfl
  | cons a as ih =>
      cases b with
      | nil =>
          constructor
          · intro h; cases h
          · intro h; cases h
      | cons b bs =>
          by_cases hab : a < b
          · simp only [keyLtB]
            rw [ite_eq_left hab]
            constructor
            · intro _; exact KeyLt.head hab
            · intro _; rfl
          · by_cases hba : b < a
            · simp only [keyLtB]
              rw [ite_eq_right hab, ite_eq_left hba]
              constructor
              · intro h; cases h
              · intro h
                cases h with
                | head hlt => exact absurd hlt hab
                | tail _ => exact absurd hba (Nat.lt_irrefl a)
            · have hEq : a = b := by omega
              rw [hEq]
              simp only [keyLtB]
              rw [ite_eq_right (Nat.lt_irrefl b), ite_eq_right (Nat.lt_irrefl b)]
              have hstep : KeyLt (b :: as) (b :: bs) ↔ KeyLt as bs := by
                constructor
                · intro h
                  cases h with
                  | head hlt => exact absurd hlt (Nat.lt_irrefl b)
                  | tail h => exact h
                · intro h; exact KeyLt.tail h
              exact (ih bs).trans hstep.symm

/-- The comparator's false value excludes `KeyLt`. -/
private theorem not_keyLt_of_keyLtB_false {a b : List Nat}
    (h : ¬ keyLtB a b = true) : ¬ KeyLt a b :=
  fun hk => h ((keyLtB_iff a b).mpr hk)

/-- Inserting a member preserves the permutation class. -/
private theorem insertMember_perm (p : List Nat × Value)
    (qs : List (List Nat × Value)) :
    (insertMember p qs).Perm (p :: qs) := by
  induction qs with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
      simp only [insertMember]
      split
      · exact List.Perm.refl _
      · exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)

/-- Membership in the insertion result. -/
private theorem mem_insertMember {p z : List Nat × Value}
    {qs : List (List Nat × Value)} (h : z ∈ insertMember p qs) :
    z = p ∨ z ∈ qs := by
  have h' : z ∈ p :: qs := List.Perm.subset (insertMember_perm p qs) h
  simpa using h'

/-- Inserting a member into a sorted list keeps it sorted. -/
private theorem insertMember_sorted (p : List Nat × Value) :
    ∀ qs : List (List Nat × Value),
      membersSorted qs → membersSorted (insertMember p qs) := by
  intro qs
  induction qs with
  | nil =>
      intro _
      simp [membersSorted, insertMember]
  | cons q qs ih =>
      intro hqs
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hqs
      simp only [membersSorted, insertMember]
      by_cases hlt : keyLtB p.1 q.1 = true
      · rw [ite_eq_left hlt, List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with he | hz'
          · rw [he]
            exact keyLt_not_of_keyLt ((keyLtB_iff p.1 q.1).mp hlt)
          · exact not_keyLt_of_trans ((keyLtB_iff p.1 q.1).mp hlt) (hhead z hz')
        · exact hqs
      · rw [ite_eq_right hlt, List.pairwise_cons]
        refine ⟨?_, ih htail⟩
        intro z hz
        rcases mem_insertMember hz with he | hz'
        · rw [he]
          exact not_keyLt_of_keyLtB_false hlt
        · exact hhead z hz'

/-- The member list predicate is the membership predicate. -/
private theorem membersEncodable_iff {ms : List (List Nat × Value)} :
    Zjson.JsonCodec.membersEncodable ms ↔
      ∀ z ∈ ms,
        (∀ c ∈ z.1, CharAllowed c) ∧ Zjson.JsonCodec.Encodable z.2 := by
  induction ms with
  | nil =>
      constructor
      · intro _ z hz; cases hz
      · intro _; simp [Zjson.JsonCodec.membersEncodable]
  | cons p ps ih =>
      obtain ⟨k, v⟩ := p
      change ((∀ c ∈ k, CharAllowed c) ∧ Zjson.JsonCodec.Encodable v ∧
        Zjson.JsonCodec.membersEncodable ps) ↔ _
      constructor
      · intro h z hz
        rcases h with ⟨h1, h2⟩
        rcases List.mem_cons.mp hz with he | hz'
        · rw [he]; exact ⟨h1, h2.1⟩
        · exact ih.mp h2.2 z hz'
      · intro h
        refine ⟨(h (k, v) (by simp)).1, ?_⟩
        exact ⟨(h (k, v) (by simp)).2,
          ih.mpr (fun z hz => h z (List.mem_cons_of_mem _ hz))⟩

/-- `membersEncodable` is invariant under permutation. -/
private theorem membersEncodable_perm {ms ms' : List (List Nat × Value)}
    (h : ms'.Perm ms) :
    (Zjson.JsonCodec.membersEncodable ms' ↔
      Zjson.JsonCodec.membersEncodable ms) := by
  rw [membersEncodable_iff, membersEncodable_iff]
  exact ⟨fun H z hz => H z (h.symm.subset hz),
    fun H z hz => H z (h.subset hz)⟩

/-- The sort is a permutation. -/
theorem sortMembers_perm (ms : List (List Nat × Value)) :
    (sortMembers ms).Perm ms := by
  induction ms with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
      simp only [sortMembers]
      exact (insertMember_perm p (sortMembers ps)).trans (List.Perm.cons p ih)

/-- The sort's output is key-ordered. -/
theorem sortMembers_sorted (ms : List (List Nat × Value)) :
    membersSorted (sortMembers ms) := by
  induction ms with
  | nil => simp [sortMembers, membersSorted]
  | cons p ps ih =>
      simp only [sortMembers]
      exact insertMember_sorted p (sortMembers ps) ih

/-- A sorted permutation preserves the object's encodability. -/
theorem sortedPermutation_encodable {ms ms' : List (List Nat × Value)}
    (h : sortedPermutation ms ms') :
    (Zjson.JsonCodec.Encodable (.object ms') ↔
      Zjson.JsonCodec.Encodable (.object ms)) := by
  exact membersEncodable_perm h.1

/-! ### O4 — Strict-integer bound and refusal -/

/-- `OPT_STRICT_INTEGER` admits magnitudes up to `2^53 - 1`. -/
def maxStrictInteger : Nat := 9007199254740991

/-- The sign-independent strict-integer predicate. -/
def PyLong.StrictOk (n : PyLong) : Prop := n.value ≤ maxStrictInteger

/-- A magnitude above the bound is refused. -/
theorem PyLong.strictInteger_refused (n : PyLong)
    (h : maxStrictInteger < n.value) : ¬ n.StrictOk := by
  exact Nat.not_le_of_lt h

/-- A magnitude within the bound is admitted. -/
theorem PyLong.strictInteger_admitted (n : PyLong)
    (h : n.value ≤ maxStrictInteger) : n.StrictOk := by
  exact h

/-! ### O5 — Indent and newline layout over an abstract renderer -/

/-- One newline byte. -/
def newline : Bytes := literal [0x0A]

/-- `n` space bytes. -/
def spaces : Nat → Bytes
  | 0 => ByteString.empty
  | n + 1 => 0x20 +: spaces n

/-- A newline followed by `n` spaces. -/
def newlineIndent (n : Nat) : Bytes := newline ++ spaces n

/-- Space runs concatenate. -/
private theorem spaces_add (m n : Nat) :
    spaces (m + n) = spaces m ++ spaces n := by
  induction m with
  | zero => simp [spaces, ByteString.empty_append]
  | succ m ih =>
      have h : m + 1 + n = (m + n) + 1 := by omega
      rw [h]
      show 0x20 +: spaces (m + n) = (0x20 +: spaces m) ++ spaces n
      rw [ByteString.cons_append, ih]

/-- The indentation run splits at an addition. -/
theorem newlineIndent_append (m n : Nat) :
    newlineIndent (m + n) = newlineIndent m ++ spaces n := by
  unfold newlineIndent
  rw [spaces_add, ByteString.append_assoc]

/-- The layout renderer as an interface: an emit function and the two layout
facts the option bits require.  The concrete renderer is E2/D1's. -/
structure LayoutRenderer where
  /-- Emit the document for a value at a depth. -/
  emit : DumpsOptions → Nat → Value → Bytes
  /-- `OPT_APPEND_NEWLINE` adds exactly one trailing newline. -/
  appendNewline_spec : ∀ (o : DumpsOptions) (d : Nat) (v : Value),
      o.appendNewline = true →
        emit o d v = emit { o with appendNewline := false } d v ++ newline
  /-- `OPT_INDENT_2` puts a newline after the open brace and the outer indent
  before the close. -/
  objectIndent_spec : ∀ (o : DumpsOptions) (d : Nat)
      (ms : List (List Nat × Value)),
      o.indent2 = true → ms ≠ [] →
        ∃ inner : Bytes,
          emit o d (.object ms) =
            literal [0x7B] ++ (newlineIndent (2 * (d + 1)) ++
              (inner ++ (newlineIndent (2 * d) ++ literal [0x7D])))

/-- The indented object's close is the outer indent and the brace. -/
theorem LayoutRenderer.objectIndent_suffix (R : LayoutRenderer)
    (o : DumpsOptions) (d : Nat) (ms : List (List Nat × Value))
    (h : o.indent2 = true) (hne : ms ≠ []) :
    ∃ p : Bytes,
      R.emit o d (.object ms) = p ++ (newlineIndent (2 * d) ++ literal [0x7D]) := by
  obtain ⟨inner, hinner⟩ := R.objectIndent_spec o d ms h hne
  refine ⟨literal [0x7B] ++ (newlineIndent (2 * (d + 1)) ++ inner), ?_⟩
  rw [hinner]
  simp only [ByteString.append_assoc]

/-! ### O6 — Temporal and UUID text -/

/-- `n` zero bytes. -/
def zeros : Nat → Bytes
  | 0 => ByteString.empty
  | n + 1 => 0x30 +: zeros n

/-- Left-zero-pad a natural's decimal text to `width` bytes. -/
def padNat (width n : Nat) : Bytes :=
  zeros (width - (PyJson.decimalText n).size) ++ PyJson.decimalText n

/-- `YYYY-MM-DD`. -/
def dateText (y mo d : Nat) : Bytes :=
  padNat 4 y ++ literal [0x2D] ++ padNat 2 mo ++ literal [0x2D] ++
    padNat 2 d

/-- `HH:MM:SS` and, on a nonzero microsecond, `.ffffff`. -/
def clockText (h mi s micro : Nat) : Bytes :=
  padNat 2 h ++ literal [0x3A] ++ padNat 2 mi ++ literal [0x3A] ++
    padNat 2 s ++
    (if micro = 0 then ByteString.empty else
      literal [0x2E] ++ padNat 6 micro)

/-- The offset in minutes, rounded to nearest from microseconds. -/
def offsetMinutes (us : Int) : Nat :=
  (us.natAbs + 30000000) / 60000000

/-- `±HH:MM`, sign kept. -/
def offsetText (us : Int) : Bytes :=
  (if us < 0 then literal [0x2D] else literal [0x2B]) ++
    padNat 2 (offsetMinutes us / 60) ++ literal [0x3A] ++
    padNat 2 (offsetMinutes us % 60)

/-- The datetime text, with no offset for a naive value. -/
def datetimeText (y mo d h mi s micro : Nat) (off : Option Int) : Bytes :=
  dateText y mo d ++ literal [0x54] ++ clockText h mi s micro ++
    (match off with
     | none => ByteString.empty
     | some us => offsetText us)

/-- The byte list's code points. -/
def byteCodePoints (bs : Bytes) : List Nat :=
  bs.toList.map (fun b => b.toNat)

/-- One lowercase hexadecimal digit. -/
def hexDigit (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (0x30 + n)
  else UInt8.ofNat (0x61 + (n - 10))

/-- The canonical lowercase 36-character UUID text. -/
def uuidText (bits : Nat) : Bytes :=
  literal ((List.range 32).flatMap (fun i =>
    (if i = 8 ∨ i = 12 ∨ i = 16 ∨ i = 20 then [0x2D] else []) ++
      [hexDigit (bits / 16 ^ (31 - i) % 16)]))

/-- The tagged adapter object attached to a graph cell. -/
inductive AdapterObj where
  | date (y m d : Nat)
  | datetime (y mo d h mi s micro : Nat) (off : Option Int)
  | time (h mi s micro : Nat) (tz : Option Int)
  | uuid (bits : Nat)
  | enum (value : ObjId)
  | dataclass (fields : List (List Nat × ObjId))
  | numpy
  | unsupported (typeName : String)
deriving Repr, DecidableEq

/-- The scalar text of an adapter object, or a refusal, or none for a
container adapter. -/
def AdapterObj.scalarText : AdapterObj → Option (Except AdapterError Bytes)
  | .date y m d => some (.ok (dateText y m d))
  | .datetime y mo d h mi s micro off =>
      some (.ok (datetimeText y mo d h mi s micro off))
  | .time h mi s micro none => some (.ok (clockText h mi s micro))
  | .time _ _ _ _ (some _) => some (.error .timeTzinfoSet)
  | .uuid bits => some (.ok (uuidText bits))
  | _ => none

/-- The UUID text's byte list. -/
private theorem uuidText_toList (bits : Nat) :
    (uuidText bits).toList =
      (List.range 32).flatMap (fun i =>
        (if i = 8 ∨ i = 12 ∨ i = 16 ∨ i = 20 then [0x2D] else []) ++
          [hexDigit (bits / 16 ^ (31 - i) % 16)]) := by
  simp only [uuidText, ByteString.toList_literal]

/-- A hexadecimal digit below 16 is a decimal or a lowercase hex digit. -/
private theorem hexDigit_mem {n : Nat} (h : n < 16) :
    (0x30 ≤ hexDigit n ∧ hexDigit n ≤ 0x39) ∨
      (0x61 ≤ hexDigit n ∧ hexDigit n ≤ 0x66) := by
  by_cases h10 : n < 10
  · left
    have hd : hexDigit n = UInt8.ofNat (0x30 + n) := by
      simp [hexDigit, h10]
    constructor
    · rw [hd]
      simpa using PyJson.u8_le_ofNat_ofNat (a := 0x30) (b := 0x30 + n)
        (by omega) (by show 0x30 + n < 256; omega)
    · rw [hd]
      simpa using PyJson.u8_le_ofNat_ofNat (a := 0x30 + n) (b := 0x39)
        (by omega) (by show 0x39 < 256; decide)
  · right
    have hd : hexDigit n = UInt8.ofNat (0x61 + (n - 10)) := by
      simp [hexDigit, h10]
    constructor
    · rw [hd]
      simpa using PyJson.u8_le_ofNat_ofNat (a := 0x61) (b := 0x61 + (n - 10))
        (by omega) (by show 0x61 + (n - 10) < 256; omega)
    · rw [hd]
      simpa using PyJson.u8_le_ofNat_ofNat (a := 0x61 + (n - 10)) (b := 0x66)
        (by omega) (by show 0x66 < 256; decide)

/-- The UUID text is 36 characters. -/
theorem uuidText_size (bits : Nat) (_h : bits < 2 ^ 128) :
    (uuidText bits).size = 36 := by
  simp only [uuidText, ByteString.size_literal]
  rfl

/-- Every UUID byte is a dash, a decimal digit or a lowercase hex digit. -/
theorem uuidText_chars (bits : Nat) (_h : bits < 2 ^ 128) :
    ∀ b ∈ (uuidText bits).toList,
      b = 0x2D ∨ (0x30 ≤ b ∧ b ≤ 0x39) ∨ (0x61 ≤ b ∧ b ≤ 0x66) := by
  intro b hb
  rw [uuidText_toList] at hb
  rcases List.mem_flatMap.mp hb with ⟨i, _hi, hbi⟩
  rcases List.mem_append.mp hbi with hb1 | hb2
  · by_cases hcond : i = 8 ∨ i = 12 ∨ i = 16 ∨ i = 20
    · rw [ite_eq_left hcond] at hb1
      exact Or.inl (List.mem_singleton.mp hb1)
    · rw [ite_eq_right hcond] at hb1
      cases hb1
  · have hb2' : b = hexDigit (bits / 16 ^ (31 - i) % 16) :=
      List.mem_singleton.mp hb2
    rw [hb2']
    right
    exact hexDigit_mem (Nat.mod_lt (bits / 16 ^ (31 - i)) (y := 16) (by decide))

/-! ### O7 — Non-string key text and eligibility -/

/-- A key that is not an adapter object. -/
inductive KeyScalar where
  | str (s : PyStr)
  | int (n : PyLong)
  | float (f : Float)
  | bool (b : Bool)
  | none
deriving DecidableEq, Repr

/-- A key: a scalar, an adapter object, or an enum's `.value` scalar. -/
inductive KeyValue where
  | scalar (k : KeyScalar)
  | adapter (a : AdapterObj)
  | enumValue (k : KeyScalar)
deriving Repr

/-- The float key text as an interface: a finite float renders to an RFC
number.  The concrete renderer is E2/D1's. -/
structure FloatKeyText where
  /-- Render a float key. -/
  render : Float → Bytes
  /-- A finite float's text is an RFC 8259 number. -/
  rfc : ∀ f : Float, f.isFinite = true → RfcNumber (render f)

/-- A scalar key's text. -/
def KeyScalar.text (k : KeyScalar) (fk : FloatKeyText) : Bytes :=
  match k with
  | .str s => Zjson.JsonCodec.encodeChars s.codePoints
  | .int n => n.lexeme
  | .float f => fk.render f
  | .bool true => literal [0x74, 0x72, 0x75, 0x65]
  | .bool false => literal [0x66, 0x61, 0x6C, 0x73, 0x65]
  | .none => literal [0x6E, 0x75, 0x6C, 0x6C]

/-- A key's text, or the adapter's refusal. -/
def KeyValue.text (kv : KeyValue) (fk : FloatKeyText) :
    Except AdapterError Bytes :=
  match kv with
  | .scalar k => .ok (k.text fk)
  | .adapter a =>
      match a.scalarText with
      | some r => r
      | none => .error (.unsupportedType "key")
  | .enumValue k => .ok (k.text fk)

/-- A key is eligible when it is a string or the flag admits non-string keys. -/
def KeyValue.eligibleB (kv : KeyValue) (o : DumpsOptions) : Bool :=
  match kv with
  | .scalar (.str _) => true
  | _ => o.nonStrKeys

/-- Without the flag, a non-string key is ineligible. -/
theorem keyEligibleB_refused (o : DumpsOptions) (hn : o.nonStrKeys = false)
    (kv : KeyValue) (hstr : ∀ s : PyStr, kv ≠ .scalar (.str s)) :
    kv.eligibleB o = false := by
  cases kv with
  | scalar k =>
      cases k with
      | str s => exact absurd rfl (hstr s)
      | int n => simp [KeyValue.eligibleB, hn]
      | float f => simp [KeyValue.eligibleB, hn]
      | bool b => simp [KeyValue.eligibleB, hn]
      | none => simp [KeyValue.eligibleB, hn]
  | adapter a => simp [KeyValue.eligibleB, hn]
  | enumValue k => simp [KeyValue.eligibleB, hn]

/-- With the flag, every key is eligible. -/
theorem keyEligibleB_admitted (o : DumpsOptions) (h : o.nonStrKeys = true)
    (kv : KeyValue) : kv.eligibleB o = true := by
  cases kv with
  | scalar k =>
      cases k with
      | str s => simp [KeyValue.eligibleB]
      | int n => simp [KeyValue.eligibleB, h]
      | float f => simp [KeyValue.eligibleB, h]
      | bool b => simp [KeyValue.eligibleB, h]
      | none => simp [KeyValue.eligibleB, h]
  | adapter a => simp [KeyValue.eligibleB, h]
  | enumValue k => simp [KeyValue.eligibleB, h]

/-! ### O8 — The tagged adapter graph, its extended edges and ranking -/

/-- The edges an adapter object adds beyond the heap's own children. -/
def AdapterObj.children : AdapterObj → List ObjId
  | .enum v => [v]
  | .dataclass fs => fs.map Prod.snd
  | _ => []

/-- A Python graph plus the adapter tags attached to its cells. -/
structure AdapterGraph where
  /-- The native heap graph. -/
  py : PyJson
  /-- The adapter tag of a cell, when the adapter claims it. -/
  adapters : List (ObjId × AdapterObj)

/-- The first adapter tag for an id. -/
def AdapterGraph.adapter? (g : AdapterGraph) (o : ObjId) : Option AdapterObj :=
  (g.adapters.find? (fun p => decide (p.1 = o))).map Prod.snd

/-- The extended children: the heap's children plus the adapter's edges. -/
def AdapterGraph.children (g : AdapterGraph) (o : ObjId) : List ObjId :=
  (match g.py.heap.lookup o with
   | some e => e.obj.children
   | none => []) ++
  (match g.adapter? o with
   | some a => a.children
   | none => [])

/-- The extended edge list of the tagged graph. -/
def AdapterGraph.edgeList (g : AdapterGraph) : List (ObjId × ObjId) :=
  (g.py.heap.flatMap (fun row =>
    (g.children row.1).map (fun c => (row.1, c)))) ++
  (g.adapters.flatMap (fun p =>
    (g.children p.1).map (fun c => (p.1, c))))

/-- A ranking strictly decreasing on every extended edge. -/
def AdapterGraph.Ranked (g : AdapterGraph) : Prop :=
  ∃ rank : ObjId → Nat, ∀ p ∈ g.edgeList, rank p.2 < rank p.1

/-- Reachability along the extended edges. -/
inductive AdapterGraph.Reaches (g : AdapterGraph) : ObjId → ObjId → Prop where
  | refl (o : ObjId) : AdapterGraph.Reaches g o o
  | head {a b c : ObjId} : (a, b) ∈ g.edgeList →
      AdapterGraph.Reaches g b c → AdapterGraph.Reaches g a c

/-- Reachability never increases a rank. -/
private theorem reaches_rank_le {g : AdapterGraph} {rank : ObjId → Nat}
    (hrank : ∀ p ∈ g.edgeList, rank p.2 < rank p.1)
    {a b : ObjId} (h : g.Reaches a b) : rank b ≤ rank a := by
  induction h with
  | refl => exact Nat.le_refl _
  | head he _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hrank _ he))

/-- A ranked graph has no cycle through an edge. -/
theorem AdapterGraph.Ranked.no_cycle (g : AdapterGraph) (hr : g.Ranked)
    {a b : ObjId} (he : (a, b) ∈ g.edgeList) (hrec : g.Reaches b a) : False := by
  obtain ⟨rank, hrank⟩ := hr
  exact absurd (reaches_rank_le hrank hrec) (Nat.not_le_of_lt (hrank (a, b) he))

/-- A cycle is a reachable edge back to its source. -/
def AdapterGraph.Cyclic (g : AdapterGraph) : Prop :=
  ∃ a b : ObjId, (a, b) ∈ g.edgeList ∧ g.Reaches b a

/-- A ranked graph has no cycle: the ranking strictly decreases on every edge
and is non-increasing along reachability. -/
theorem AdapterGraph.Ranked.not_cyclic (g : AdapterGraph) (hr : g.Ranked) :
    ¬ g.Cyclic := by
  rintro ⟨a, b, he, hrec⟩
  exact AdapterGraph.Ranked.no_cycle g hr he hrec

/-! ### O9 — The fuel-indexed denotation over ids and values -/

mutual

/-- The tagged denotation: a heap cell (plus its adapter tag) denotes a JSON
value at a given fuel. -/
inductive ADenote (ft : FloatText) (g : AdapterGraph)
    (dflt : ObjId → Option ObjId) : Nat → ObjId → Value → Prop where
  | null {n o} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o .none) :
      ADenote ft g dflt n o .null
  | bool {n o b} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.bool b)) :
      ADenote ft g dflt n o (.bool b)
  | int {n o l} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.int l)) :
      ADenote ft g dflt n o (.number l.lexeme)
  | float {n o f} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.float f)) :
      ADenote ft g dflt n o (.number (ft.render f))
  | str {n o s} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.str s)) :
      ADenote ft g dflt n o (.string s.codePoints)
  | bytes {n o b cs} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.bytes b))
      (hdec : PyJson.utf8Decode b = some cs) :
      ADenote ft g dflt n o (.string cs)
  | list {n o items vs} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.list items))
      (hl : ADenoteList ft g dflt n items vs) :
      ADenote ft g dflt n o (.array vs)
  | tuple {n o items vs} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.tuple items))
      (hl : ADenoteList ft g dflt n items vs) :
      ADenote ft g dflt n o (.array vs)
  | dict {n o es ms} (ha : g.adapter? o = none)
      (hd : g.py.heap.denotes o (.dict es))
      (hm : ADenoteMembers ft g dflt n es ms) :
      ADenote ft g dflt n o (.object ms)
  | date {n o y m d} (h : g.adapter? o = some (.date y m d)) :
      ADenote ft g dflt n o (.string (byteCodePoints (dateText y m d)))
  | datetime {n o y mo d h mi s micro off}
      (ht : g.adapter? o = some (.datetime y mo d h mi s micro off)) :
      ADenote ft g dflt n o
        (.string (byteCodePoints (datetimeText y mo d h mi s micro off)))
  | time {n o h mi s micro}
      (ht : g.adapter? o = some (.time h mi s micro none)) :
      ADenote ft g dflt n o (.string (byteCodePoints (clockText h mi s micro)))
  | uuid {n o bits} (h : g.adapter? o = some (.uuid bits))
      (hb : bits < 2 ^ 128) :
      ADenote ft g dflt n o (.string (byteCodePoints (uuidText bits)))
  | enum {n o v val} (h : g.adapter? o = some (.enum v))
      (hd : ADenote ft g dflt n v val) : ADenote ft g dflt n o val
  | dataclass {n o fs ms} (h : g.adapter? o = some (.dataclass fs))
      (hm : ADenoteFields ft g dflt n fs ms) :
      ADenote ft g dflt n o (.object ms)
  | callDefault {n o name o' v}
      (h : g.adapter? o = some (.unsupported name))
      (hd : dflt o = some o')
      (hv : ADenote ft g dflt n o' v) :
      ADenote ft g dflt (n + 1) o v

/-- Element-wise denotation of a list cell's items. -/
inductive ADenoteList (ft : FloatText) (g : AdapterGraph)
    (dflt : ObjId → Option ObjId) : Nat → List ObjId → List Value → Prop where
  | nil (n : Nat) : ADenoteList ft g dflt n [] []
  | cons {n o os v vs} (hd : ADenote ft g dflt n o v)
      (hr : ADenoteList ft g dflt n os vs) :
      ADenoteList ft g dflt n (o :: os) (v :: vs)

/-- Member-wise denotation of a dict cell's entries or a dataclass's fields. -/
inductive ADenoteMembers (ft : FloatText) (g : AdapterGraph)
    (dflt : ObjId → Option ObjId) :
    Nat → List (ObjId × ObjId) → List (List Nat × Value) → Prop where
  | nil (n : Nat) : ADenoteMembers ft g dflt n [] []
  | cons {n k v cs val es ms}
      (hk : ADenote ft g dflt n k (.string cs))
      (hv : ADenote ft g dflt n v val)
      (hr : ADenoteMembers ft g dflt n es ms) :
      ADenoteMembers ft g dflt n ((k, v) :: es) ((cs, val) :: ms)

/-- Member-wise denotation of a dataclass's field list: the field's key text is
carried in the adapter, its value cell denotes in the heap. -/
inductive ADenoteFields (ft : FloatText) (g : AdapterGraph)
    (dflt : ObjId → Option ObjId) :
    Nat → List (List Nat × ObjId) → List (List Nat × Value) → Prop where
  | nil (n : Nat) : ADenoteFields ft g dflt n [] []
  | cons {n cs v val fs ms}
      (hv : ADenote ft g dflt n v val)
      (hr : ADenoteFields ft g dflt n fs ms) :
      ADenoteFields ft g dflt n ((cs, v) :: fs) ((cs, val) :: ms)
end

/-- An aware `time` has no denotation. -/
theorem ADenote.time_tzinfo_refused {ft : FloatText} {g : AdapterGraph}
    {dflt : ObjId → Option ObjId} {n o h mi s micro : Nat} {tz : Int}
    (ht : g.adapter? o = some (.time h mi s micro (some tz))) :
    ¬ ∃ v : Value, ADenote ft g dflt n o v := by
  rintro ⟨v, hv⟩
  cases hv with
  | null ha' _ => rw [ha'] at ht; cases ht
  | bool ha' _ => rw [ha'] at ht; cases ht
  | int ha' _ => rw [ha'] at ht; cases ht
  | float ha' _ => rw [ha'] at ht; cases ht
  | str ha' _ => rw [ha'] at ht; cases ht
  | bytes ha' _ _ => rw [ha'] at ht; cases ht
  | list ha' _ _ => rw [ha'] at ht; cases ht
  | tuple ha' _ _ => rw [ha'] at ht; cases ht
  | dict ha' _ _ => rw [ha'] at ht; cases ht
  | date h' => rw [ht] at h'; cases h'
  | datetime h' => rw [ht] at h'; cases h'
  | time h' => rw [ht] at h'; cases h'
  | uuid h' _ => rw [ht] at h'; cases h'
  | enum h' _ => rw [ht] at h'; cases h'
  | dataclass h' _ => rw [ht] at h'; cases h'
  | callDefault h' _ _ => rw [ht] at h'; cases h'

/-- An unsupported object with no callback has no denotation. -/
theorem ADenote.unsupported_refused {ft : FloatText} {g : AdapterGraph}
    {dflt : ObjId → Option ObjId} {n o : Nat} {name : String}
    (h : g.adapter? o = some (.unsupported name)) (hd : dflt o = none) :
    ¬ ∃ v : Value, ADenote ft g dflt n o v := by
  rintro ⟨v, hv⟩
  cases hv with
  | null ha' _ => rw [ha'] at h; cases h
  | bool ha' _ => rw [ha'] at h; cases h
  | int ha' _ => rw [ha'] at h; cases h
  | float ha' _ => rw [ha'] at h; cases h
  | str ha' _ => rw [ha'] at h; cases h
  | bytes ha' _ _ => rw [ha'] at h; cases h
  | list ha' _ _ => rw [ha'] at h; cases h
  | tuple ha' _ _ => rw [ha'] at h; cases h
  | dict ha' _ _ => rw [ha'] at h; cases h
  | date h' => rw [h] at h'; cases h'
  | datetime h' => rw [h] at h'; cases h'
  | time h' => rw [h] at h'; cases h'
  | uuid h' _ => rw [h] at h'; cases h'
  | enum h' _ => rw [h] at h'; cases h'
  | dataclass h' _ => rw [h] at h'; cases h'
  | callDefault h' hd' _ => rw [hd] at hd'; cases hd'

/-- A numpy object has no denotation. -/
theorem ADenote.numpy_refused {ft : FloatText} {g : AdapterGraph}
    {dflt : ObjId → Option ObjId} {n o : Nat}
    (h : g.adapter? o = some .numpy) :
    ¬ ∃ v : Value, ADenote ft g dflt n o v := by
  rintro ⟨v, hv⟩
  cases hv with
  | null ha' _ => rw [ha'] at h; cases h
  | bool ha' _ => rw [ha'] at h; cases h
  | int ha' _ => rw [ha'] at h; cases h
  | float ha' _ => rw [ha'] at h; cases h
  | str ha' _ => rw [ha'] at h; cases h
  | bytes ha' _ _ => rw [ha'] at h; cases h
  | list ha' _ _ => rw [ha'] at h; cases h
  | tuple ha' _ _ => rw [ha'] at h; cases h
  | dict ha' _ _ => rw [ha'] at h; cases h
  | date h' => rw [h] at h'; cases h'
  | datetime h' => rw [h] at h'; cases h'
  | time h' => rw [h] at h'; cases h'
  | uuid h' _ => rw [h] at h'; cases h'
  | enum h' _ => rw [h] at h'; cases h'
  | dataclass h' _ => rw [h] at h'; cases h'
  | callDefault h' _ _ => rw [h] at h'; cases h'

/-! ### O10 — Dispatch precedence, the callback and the depth chain -/

/-- The invocation's option and default presence. -/
structure DumpsConfig where
  /-- The flag record. -/
  options : DumpsOptions
  /-- Whether a `default` callback is supplied. -/
  defaultPresent : Bool

/-- The dispatch decision for one cell. -/
inductive DispatchOutcome where
  | native
  | adapter
  | callDefault
  | refuse (e : AdapterError)
deriving DecidableEq, Repr

/-- The shipped precedence: native, adapter, `default`, refusal. -/
def dispatch (g : AdapterGraph) (cfg : DumpsConfig) (o : ObjId) :
    DispatchOutcome :=
  if (g.py.heap.lookup o).isSome then .native
  else
    match g.adapter? o with
    | none =>
        if cfg.defaultPresent then .callDefault
        else .refuse (.unsupportedType "object")
    | some .numpy => .refuse (.unsupportedType "numpy.ndarray")
    | some (.unsupported name) =>
        if cfg.defaultPresent then .callDefault
        else .refuse (.unsupportedType name)
    | some _ => .adapter

/-- What the `default` callback did. -/
inductive CallResult where
  | returned (o : ObjId)
  | raised

/-- The callback's outcome: a returned cell or the original object's refusal. -/
def defaultOutcome (name : String) :
    CallResult → Except AdapterError (Option ObjId)
  | .returned o => .ok (some o)
  | .raised => .error (.unsupportedType name)

/-- The default-callback chain budget. -/
def defaultDepthLimit : Nat := 255

/-- A bounded chain of callback calls. -/
def runDefaultChain : Nat → Nat → Except AdapterError Nat
  | 0, d => .ok d
  | n + 1, d =>
      if d < defaultDepthLimit then runDefaultChain n (d + 1)
      else .error .defaultRecursionLimit

/-- A live native cell dispatches native. -/
theorem dispatch_native (g : AdapterGraph) (cfg : DumpsConfig) (o : ObjId)
    (h : (g.py.heap.lookup o).isSome = true) :
    dispatch g cfg o = .native := by
  simp [dispatch, h]

/-- A non-native adapter that is neither numpy nor unsupported dispatches to
the adapter. -/
theorem dispatch_adapter (g : AdapterGraph) (cfg : DumpsConfig) (o : ObjId)
    (hl : (g.py.heap.lookup o).isSome = false) (a : AdapterObj)
    (h : g.adapter? o = some a) (hnp : a ≠ .numpy)
    (hu : ∀ name : String, a ≠ .unsupported name) :
    dispatch g cfg o = .adapter := by
  cases a with
  | numpy => exact absurd rfl hnp
  | unsupported name => exact absurd rfl (hu name)
  | date y m d => simp [dispatch, hl, h]
  | datetime y mo d hh mi s micro off => simp [dispatch, hl, h]
  | time hh mi s micro tz => simp [dispatch, hl, h]
  | uuid bits => simp [dispatch, hl, h]
  | enum v => simp [dispatch, hl, h]
  | dataclass fs => simp [dispatch, hl, h]

/-- An unsupported object with a callback dispatches to the callback. -/
theorem dispatch_unsupported_default (g : AdapterGraph) (cfg : DumpsConfig)
    (o : ObjId) (name : String)
    (hl : (g.py.heap.lookup o).isSome = false)
    (h : g.adapter? o = some (.unsupported name))
    (hd : cfg.defaultPresent = true) :
    dispatch g cfg o = .callDefault := by
  simp [dispatch, hl, h, hd]

/-- An unsupported object without a callback is refused. -/
theorem dispatch_unsupported_refused (g : AdapterGraph) (cfg : DumpsConfig)
    (o : ObjId) (name : String)
    (hl : (g.py.heap.lookup o).isSome = false)
    (h : g.adapter? o = some (.unsupported name))
    (hd : cfg.defaultPresent = false) :
    dispatch g cfg o = .refuse (.unsupportedType name) := by
  simp [dispatch, hl, h, hd]

/-- The chain's closed form: `n` entries from depth `d` are admitted exactly
when `d + n` is within the budget. -/
theorem runDefaultChain_eq (n d : Nat) :
    runDefaultChain n d =
      if n = 0 then .ok d
      else if d + n ≤ defaultDepthLimit then .ok (d + n)
      else .error .defaultRecursionLimit := by
  revert d
  induction n with
  | zero => intro d; simp [runDefaultChain]
  | succ n ih =>
      intro d
      rw [runDefaultChain]
      split
      · rename_i hd
        rw [ih (d + 1)]
        by_cases hn : n = 0
        · subst hn
          have hle : d + 1 ≤ defaultDepthLimit := by
            unfold defaultDepthLimit at hd ⊢
            omega
          simp [hle]
        · rw [ite_eq_right hn]
          by_cases hle : (d + 1) + n ≤ defaultDepthLimit
          · have hle' : d + (n + 1) ≤ defaultDepthLimit := by omega
            rw [ite_eq_left hle, ite_eq_left hle']
            congr 1
            omega
          · have hle' : ¬ d + (n + 1) ≤ defaultDepthLimit := by omega
            rw [ite_eq_right hle]
            exact (ite_eq_right hle').symm
      · rename_i hd
        have hle' : ¬ d + (n + 1) ≤ defaultDepthLimit := by
          unfold defaultDepthLimit at hd ⊢
          omega
        exact (ite_eq_right hle').symm

/-! ### O11 — Snapshot invariance over extended reachability -/

/-- Agreement of a second heap with the graph over the extended-reachability
closure of `ids`. -/
def AdapterGraph.AgreeOn (g : AdapterGraph) (h' : Heap)
    (ids : List ObjId) : Prop :=
  ∀ o, (∃ i ∈ ids, g.Reaches i o) →
    h'.lookup o = g.py.heap.lookup o

/-- The same tagged graph over a different heap. -/
def AdapterGraph.withHeap (g : AdapterGraph) (h : Heap) : AdapterGraph :=
  { g with py := { g.py with heap := h } }

private theorem reaches_trans {g : AdapterGraph} {a b c : ObjId}
    (h₁ : g.Reaches a b) (h₂ : g.Reaches b c) : g.Reaches a c := by
  induction h₁ with
  | refl => exact h₂
  | head he _ ih => exact AdapterGraph.Reaches.head he (ih h₂)

private theorem mem_adapters_of_adapter? {g : AdapterGraph} {o : ObjId}
    {a : AdapterObj} (h : g.adapter? o = some a) : (o, a) ∈ g.adapters := by
  unfold AdapterGraph.adapter? at h
  cases hf : g.adapters.find? (fun p => decide (p.1 = o)) with
  | none => simp [hf] at h
  | some found =>
      simp only [hf] at h
      have hmem : found ∈ g.adapters := List.mem_of_find?_eq_some hf
      have hp1 : found.1 = o := by
        have hpred : decide (found.1 = o) = true := by
          have := List.find?_some
            (p := fun q : ObjId × AdapterObj => decide (q.1 = o))
            (l := g.adapters) hf
          simpa using this
        exact of_decide_eq_true hpred
      obtain ⟨p1, p2⟩ := found
      simp only at h hp1
      subst hp1
      cases h
      simpa using hmem

private theorem mem_edge_of_child {g : AdapterGraph} {o c : ObjId}
    (hc : c ∈ g.children o) : (o, c) ∈ g.edgeList := by
  rw [AdapterGraph.children, List.mem_append] at hc
  rcases hc with hc | hc
  · cases hl : g.py.heap.lookup o with
    | none => simp [hl] at hc
    | some e =>
        have hrow : (o, e) ∈ g.py.heap := Heap.row_mem_of_lookup hl
        simp only [hl] at hc
        apply List.mem_append_left
        rw [List.mem_flatMap]
        refine ⟨(o, e), hrow, ?_⟩
        rw [List.mem_map]
        refine ⟨c, ?_, rfl⟩
        show c ∈ g.children o
        simp only [AdapterGraph.children, hl]
        exact List.mem_append_left _ hc
  · cases had : g.adapter? o with
    | none => simp [had] at hc
    | some a =>
        have hmem : (o, a) ∈ g.adapters := mem_adapters_of_adapter? had
        simp only [had] at hc
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨(o, a), hmem, ?_⟩
        rw [List.mem_map]
        refine ⟨c, ?_, rfl⟩
        show c ∈ g.children o
        simp only [AdapterGraph.children, had]
        exact List.mem_append_right _ hc

private theorem denotes_withHeap {g : AdapterGraph} {ids : List ObjId} {h' : Heap}
    (hagree : g.AgreeOn h' ids) {o : ObjId} {k : PyObject}
    (ho : ∃ i ∈ ids, g.Reaches i o) (hd : g.py.heap.denotes o k) :
    (g.withHeap h').py.heap.denotes o k := by
  obtain ⟨e, hl, he⟩ := hd
  refine ⟨e, ?_, he⟩
  show h'.lookup o = some e
  rw [hagree o ho]
  exact hl

private theorem reach_from {g : AdapterGraph} {ids : List ObjId} {o c : ObjId}
    (ho : ∃ i ∈ ids, g.Reaches i o) (hc : c ∈ g.children o) :
    ∃ i ∈ ids, g.Reaches i c := by
  obtain ⟨i, hi, hre⟩ := ho
  exact ⟨i, hi, reaches_trans hre (.head (mem_edge_of_child hc) (.refl c))⟩

private def Snap1 (ft : FloatText) (g : AdapterGraph) (dflt : ObjId → Option ObjId)
    (n : Nat) (o : ObjId) (v : Value) (_ : ADenote ft g dflt n o v) : Prop :=
  ∀ (ids : List ObjId) (h' : Heap), g.AgreeOn h' ids →
    (∀ (a b : ObjId), dflt a = some b →
      (∃ i ∈ ids, g.Reaches i a) → ∃ i ∈ ids, g.Reaches i b) →
    (∃ i ∈ ids, g.Reaches i o) → ADenote ft (g.withHeap h') dflt n o v

private def Snap2 (ft : FloatText) (g : AdapterGraph) (dflt : ObjId → Option ObjId)
    (n : Nat) (items : List ObjId) (vs : List Value)
    (_ : ADenoteList ft g dflt n items vs) : Prop :=
  ∀ (ids : List ObjId) (h' : Heap), g.AgreeOn h' ids →
    (∀ (a b : ObjId), dflt a = some b →
      (∃ i ∈ ids, g.Reaches i a) → ∃ i ∈ ids, g.Reaches i b) →
    (∀ i ∈ items, ∃ j ∈ ids, g.Reaches j i) →
    ADenoteList ft (g.withHeap h') dflt n items vs

private def Snap3 (ft : FloatText) (g : AdapterGraph) (dflt : ObjId → Option ObjId)
    (n : Nat) (es : List (ObjId × ObjId)) (ms : List (List Nat × Value))
    (_ : ADenoteMembers ft g dflt n es ms) : Prop :=
  ∀ (ids : List ObjId) (h' : Heap), g.AgreeOn h' ids →
    (∀ (a b : ObjId), dflt a = some b →
      (∃ i ∈ ids, g.Reaches i a) → ∃ i ∈ ids, g.Reaches i b) →
    (∀ p ∈ es, (∃ j ∈ ids, g.Reaches j p.1) ∧
      ∃ j ∈ ids, g.Reaches j p.2) →
    ADenoteMembers ft (g.withHeap h') dflt n es ms

private def Snap4 (ft : FloatText) (g : AdapterGraph) (dflt : ObjId → Option ObjId)
    (n : Nat) (fs : List (List Nat × ObjId)) (ms : List (List Nat × Value))
    (_ : ADenoteFields ft g dflt n fs ms) : Prop :=
  ∀ (ids : List ObjId) (h' : Heap), g.AgreeOn h' ids →
    (∀ (a b : ObjId), dflt a = some b →
      (∃ i ∈ ids, g.Reaches i a) → ∃ i ∈ ids, g.Reaches i b) →
    (∀ p ∈ fs, ∃ j ∈ ids, g.Reaches j p.2) →
    ADenoteFields ft (g.withHeap h') dflt n fs ms

private theorem snap_all {ft : FloatText} {g : AdapterGraph}
    {dflt : ObjId → Option ObjId} {n : Nat} {o : ObjId} {v : Value}
    (hd : ADenote ft g dflt n o v) : Snap1 ft g dflt n o v hd :=
  @ADenote.rec ft g dflt
    (motive_1 := Snap1 ft g dflt)
    (motive_2 := Snap2 ft g dflt)
    (motive_3 := Snap3 ft g dflt)
    (motive_4 := Snap4 ft g dflt)
    (fun {n o} ha hden ids h' hagree hclosed ho =>
      .null (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden))
    (fun {n o b} ha hden ids h' hagree hclosed ho =>
      .bool (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden))
    (fun {n o l} ha hden ids h' hagree hclosed ho =>
      .int (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden))
    (fun {n o f} ha hden ids h' hagree hclosed ho =>
      .float (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden))
    (fun {n o s} ha hden ids h' hagree hclosed ho =>
      .str (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden))
    (fun {n o b cs} ha hden hdec ids h' hagree hclosed ho =>
      .bytes (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden) hdec)
    (fun {n o items vs} ha hden hl ih ids h' hagree hclosed ho =>
      .list (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden)
        (ih ids h' hagree hclosed (fun i hi => by
          obtain ⟨e, hl', he⟩ := hden
          exact reach_from ho (by
            show i ∈ g.children o
            simp only [AdapterGraph.children, hl']
            rw [he]
            exact List.mem_append_left _ hi))))
    (fun {n o items vs} ha hden hl ih ids h' hagree hclosed ho =>
      .tuple (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden)
        (ih ids h' hagree hclosed (fun i hi => by
          obtain ⟨e, hl', he⟩ := hden
          exact reach_from ho (by
            show i ∈ g.children o
            simp only [AdapterGraph.children, hl']
            rw [he]
            exact List.mem_append_left _ hi))))
    (fun {n o es ms} ha hden hm ih ids h' hagree hclosed ho =>
      .dict (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha)
        (denotes_withHeap hagree ho hden)
        (ih ids h' hagree hclosed (fun p hp => by
          obtain ⟨e, hl', he⟩ := hden
          have hchild : ∀ c ∈ p.1 :: p.2 :: [], c ∈ g.children o := by
            intro c hc
            show c ∈ g.children o
            simp only [AdapterGraph.children, hl']
            rw [he]
            exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, by simpa using hc⟩)
          exact ⟨reach_from ho (hchild p.1 (by simp)),
            reach_from ho (hchild p.2 (by simp))⟩)))
    (fun {n o y m d} ha ids h' hagree hclosed ho =>
      .date (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha))
    (fun {n o y mo d h mi s micro off} ht ids h' hagree hclosed ho =>
      .datetime (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ht))
    (fun {n o h mi s micro} ht ids h' hagree hclosed ho =>
      .time (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ht))
    (fun {n o bits} ha hb ids h' hagree hclosed ho =>
      .uuid (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using ha) hb)
    (fun {n o v val} had hden ih ids h' hagree hclosed ho =>
      .enum (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using had)
        (ih ids h' hagree hclosed (reach_from ho (by
          show v ∈ g.children o
          simp [AdapterGraph.children, had, AdapterObj.children]))))
    (fun {n o fs ms} had hm ih ids h' hagree hclosed ho =>
      .dataclass (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using had)
        (ih ids h' hagree hclosed (fun p hp => by
          exact reach_from ho (by
            show p.2 ∈ g.children o
            simp only [AdapterGraph.children, had, AdapterObj.children]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))))
    (fun {n o name o' v} had hdflt hv ih ids h' hagree hclosed ho =>
      .callDefault (by simpa [AdapterGraph.withHeap, AdapterGraph.adapter?] using had)
        hdflt (ih ids h' hagree hclosed (hclosed o o' hdflt ho)))
    (fun n ids h' hagree hclosed hitem => .nil n)
    (fun {n o os v vs} hd hr ihd ihr ids h' hagree hclosed hitem =>
      .cons (ihd ids h' hagree hclosed (hitem o (by simp)))
        (ihr ids h' hagree hclosed (fun i hi => hitem i (by simp [hi]))))
    (fun n ids h' hagree hclosed hpair => .nil n)
    (fun {n k v cs val es ms} hk hv hr ihk ihv ihr ids h' hagree hclosed hpair =>
      .cons (ihk ids h' hagree hclosed (hpair (k, v) (by simp)).1)
        (ihv ids h' hagree hclosed (hpair (k, v) (by simp)).2)
        (ihr ids h' hagree hclosed (fun p hp => hpair p (by simp [hp]))))
    (fun n ids h' hagree hclosed hfield => .nil n)
    (fun {n cs v val fs ms} hv hr ihv ihr ids h' hagree hclosed hfield =>
      .cons (ihv ids h' hagree hclosed (hfield (cs, v) (by simp)))
        (ihr ids h' hagree hclosed (fun p hp => hfield p (by simp [hp]))))
    n o v hd

private theorem snap_denote {ft : FloatText} {g : AdapterGraph}
    {dflt : ObjId → Option ObjId} {n : Nat} {ids : List ObjId} {h' : Heap}
    (hagree : g.AgreeOn h' ids)
    (hclosed : ∀ (o o' : ObjId), dflt o = some o' →
      (∃ i ∈ ids, g.Reaches i o) → ∃ i ∈ ids, g.Reaches i o')
    {o : ObjId} (ho : ∃ i ∈ ids, g.Reaches i o) {v : Value}
    (hd : ADenote ft g dflt n o v) :
    ADenote ft (g.withHeap h') dflt n o v :=
  snap_all hd ids h' hagree hclosed ho

/-- A cell's denotation survives a heap that agrees over the snapshot. -/
theorem ADenote.snapshot_stable {ft : FloatText} {g : AdapterGraph}
    {dflt : ObjId → Option ObjId} {n : Nat} {ids : List ObjId}
    {h' : Heap} (hagree : g.AgreeOn h' ids)
    (hclosed : ∀ (o o' : ObjId), dflt o = some o' →
      (∃ i ∈ ids, g.Reaches i o) → ∃ i ∈ ids, g.Reaches i o')
    {o : ObjId} (ho : o ∈ ids) {v : Value}
    (hd : ADenote ft g dflt n o v) :
    ADenote ft (g.withHeap h') dflt n o v :=
  snap_denote hagree hclosed ⟨o, ho, AdapterGraph.Reaches.refl o⟩ hd

/-! ### O12 — NaN/Inf and `.other` exclusions -/

/-- The finite-payload invariant excludes a non-finite float cell. -/
theorem nonFiniteFloat_excluded {h : Heap} (hp : h.JsonPayloads = true)
    {o : ObjId} {e : HeapObject} (hl : h.lookup o = some e) {f : Float}
    (he : e.obj = .float f) (hn : f.isFinite = false) : False := by
  have hp' := Heap.jsonPayload_of_lookup hp hl
  rw [he] at hp'
  simp [PyObject.jsonPayloadB, hn] at hp'

/-- A native `.other` cell with no adapter tag has no denotation. -/
theorem other_notDenoted {ft : FloatText} {g : AdapterGraph}
    {dflt : ObjId → Option ObjId} {n o : Nat} {name : String}
    (ha : g.adapter? o = none)
    (hd : g.py.heap.denotes o (.other name)) :
    ¬ ∃ v : Value, ADenote ft g dflt n o v := by
  rintro ⟨v, hv⟩
  cases hv with
  | null _ hd' => cases Heap.denotes_functional hd' hd
  | bool _ hd' => cases Heap.denotes_functional hd' hd
  | int _ hd' => cases Heap.denotes_functional hd' hd
  | float _ hd' => cases Heap.denotes_functional hd' hd
  | str _ hd' => cases Heap.denotes_functional hd' hd
  | bytes _ hd' _ => cases Heap.denotes_functional hd' hd
  | list _ hd' _ => cases Heap.denotes_functional hd' hd
  | tuple _ hd' _ => cases Heap.denotes_functional hd' hd
  | dict _ hd' _ => cases Heap.denotes_functional hd' hd
  | date h' => rw [ha] at h'; cases h'
  | datetime h' => rw [ha] at h'; cases h'
  | time h' => rw [ha] at h'; cases h'
  | uuid h' _ => rw [ha] at h'; cases h'
  | enum h' _ => rw [ha] at h'; cases h'
  | dataclass h' _ => rw [ha] at h'; cases h'
  | callDefault h' _ _ => rw [ha] at h'; cases h'

/-! ### Axiom census -/

#print axioms DumpsOptions
#print axioms optIndent2
#print axioms optNonStrKeys
#print axioms optSortKeys
#print axioms optStrictInteger
#print axioms optAppendNewline
#print axioms AdapterError
#print axioms ofBits_ext

#print axioms objectSet
#print axioms objectNormalizeLast
#print axioms objectNormalizeFirst
#print axioms objectNormalizeLast_keys
#print axioms objectNormalizeLast_keys_nodup
#print axioms objectNormalizeLast_idempotent
#print axioms objectNormalizeLast_encodable

#print axioms DuplicatePolicy
#print axioms LoadsOptions
#print axioms LoadsOptions.shipped
#print axioms LoadsOptions.normalize
#print axioms LoadsOptions.shipped_normalize

#print axioms KeyLt
#print axioms keyLtB
#print axioms membersSorted
#print axioms sortedPermutation
#print axioms insertMember
#print axioms sortMembers
#print axioms keyLtB_iff
#print axioms sortMembers_perm
#print axioms sortMembers_sorted
#print axioms sortedPermutation_encodable

#print axioms maxStrictInteger
#print axioms PyLong.StrictOk
#print axioms PyLong.strictInteger_refused
#print axioms PyLong.strictInteger_admitted

#print axioms newline
#print axioms spaces
#print axioms newlineIndent
#print axioms newlineIndent_append
#print axioms LayoutRenderer
#print axioms LayoutRenderer.objectIndent_suffix

#print axioms zeros
#print axioms padNat
#print axioms dateText
#print axioms clockText
#print axioms offsetMinutes
#print axioms offsetText
#print axioms datetimeText
#print axioms byteCodePoints
#print axioms hexDigit
#print axioms uuidText
#print axioms AdapterObj
#print axioms AdapterObj.scalarText
#print axioms uuidText_size
#print axioms uuidText_chars

#print axioms KeyScalar
#print axioms KeyValue
#print axioms FloatKeyText
#print axioms KeyScalar.text
#print axioms KeyValue.text
#print axioms KeyValue.eligibleB
#print axioms keyEligibleB_refused
#print axioms keyEligibleB_admitted

#print axioms AdapterObj.children
#print axioms AdapterGraph
#print axioms AdapterGraph.adapter?
#print axioms AdapterGraph.children
#print axioms AdapterGraph.edgeList
#print axioms AdapterGraph.Ranked
#print axioms AdapterGraph.Reaches
#print axioms AdapterGraph.Ranked.no_cycle
#print axioms AdapterGraph.Cyclic
#print axioms AdapterGraph.Ranked.not_cyclic

#print axioms ADenote
#print axioms ADenoteList
#print axioms ADenoteMembers
#print axioms ADenoteFields
#print axioms ADenote.time_tzinfo_refused
#print axioms ADenote.unsupported_refused
#print axioms ADenote.numpy_refused

#print axioms DumpsConfig
#print axioms DispatchOutcome
#print axioms dispatch
#print axioms CallResult
#print axioms defaultOutcome
#print axioms defaultDepthLimit
#print axioms runDefaultChain
#print axioms dispatch_native
#print axioms dispatch_adapter
#print axioms dispatch_unsupported_default
#print axioms dispatch_unsupported_refused
#print axioms runDefaultChain_eq

#print axioms AdapterGraph.AgreeOn
#print axioms AdapterGraph.withHeap
#print axioms ADenote.snapshot_stable

#print axioms nonFiniteFloat_excluded
#print axioms other_notDenoted

end Zjson.CPython
