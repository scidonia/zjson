/-
Source-level denotation for `encodeSortedItems` in
`python/src/zigolean_json_ext.zig`.

The slice is pinned by exact text and SHA-256 digest.  The model follows the
source order: the adjacent-order pre-scan over `items[1..]` using the
`sortItemsLessThan` comparator (`sliceLessThan` on the item bodies, proved
lexicographic in `SliceLessThanSource`), the conditionally invoked
`std.mem.sort` on the mutable item slice, and the indent/compact emission loop
that stops at the first writer error and calls `endObjectAt` only after every
item is written.

`std.mem.sort` is modeled by `sortItemsSpec`, the stable insertion sort under
the pinned `sortItemsLessThan` comparator over item bodies; `sortItemsSpec_perm`
and `sortItemsSpec_sorted` prove its output is a sorted permutation of the
input, and `sortItemsSpec_stable` proves equal-key elements keep input order.
It is invoked only when the pre-scan finds a descending adjacent pair;
with an already-ordered input the source leaves the item list untouched.
The function performs no reference-count operations; callers own and release
`SortItem.owned` references.  `Encoder.Checks` verifies the pinned source
anchor and digest shape.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.Theory.ZigSubset.Encoder.SliceLessThanSource

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

/-! ## Pinned source slice -/

/-- Exact text of `encodeSortedItems`
(`python/src/zigolean_json_ext.zig:3368-3395`),
sha256 `c284058e144280b9dd20efc15100e208a665fe8feac5778c99e4593ed12996a1`. -/
def encodeSortedItemsSourceText : String :=
  "fn encodeSortedItems(\n" ++
  "    ctx: *EncodeCtx,\n" ++
  "    c: *json_encode.Cursor,\n" ++
  "    items: []SortItem,\n" ++
  ") EncodeFailure!void {\n" ++
  "    var sorted = true;\n" ++
  "    var i: usize = 1;\n" ++
  "    while (i < items.len) : (i += 1) {\n" ++
  "        if (sortItemsLessThan({}, items[i], items[i - 1])) {\n" ++
  "            sorted = false;\n" ++
  "            break;\n" ++
  "        }\n" ++
  "    }\n" ++
  "    if (!sorted) {\n" ++
  "        std.mem.sort(SortItem, items, {}, sortItemsLessThan);\n" ++
  "    }\n" ++
  "    var first = true;\n" ++
  "    if (ctx.enc.opts.indent_2) {\n" ++
  "        for (items) |item| {\n" ++
  "            try encodeEntryTextIndented(ctx, c, &first, item.body, item.value);\n" ++
  "        }\n" ++
  "    } else {\n" ++
  "        for (items) |item| {\n" ++
  "            try encodeEntryTextCompact(ctx, c, &first, item.body, item.value);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    return ctx.enc.endObjectAt(c, true);\n" ++
  "}\n"

def encodeSortedItemsSha256 : String :=
  "c284058e144280b9dd20efc15100e208a665fe8feac5778c99e4593ed12996a1"

theorem encodeSortedItems_pin_shape :
    encodeSortedItemsSha256.length = 64 := by decide

/-! ## Item observations and comparator -/

/-- One `SortItem`: its serialized key text body, value observation, and the
optional owned key-text reference the caller releases after emission. -/
structure SortItemObs where
  body : List UInt8
  value : Nat
  owned : Option Nat
deriving Repr, DecidableEq

/-- The source `sortItemsLessThan` comparator: lexicographic byte order on the
two item bodies. -/
def sortItemsLessThanSource (lhs rhs : SortItemObs) : Bool :=
  sliceLessThanSource lhs.body rhs.body

/-! ## Strict lexicographic order lemmas -/

private theorem uint8_eq_of_not_lt {x y : UInt8}
    (hxy : ¬ x < y) (hyx : ¬ y < x) : x = y := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.lt_iff_toNat_lt] at hxy hyx
  omega

private inductive SliceLtProp : List UInt8 → List UInt8 → Prop
  | nil {b : UInt8} {bs : List UInt8} : SliceLtProp [] (b :: bs)
  | head {a b : UInt8} {as bs : List UInt8} (h : a < b) :
      SliceLtProp (a :: as) (b :: bs)
  | tail {a : UInt8} {as bs : List UInt8} (h : SliceLtProp as bs) :
      SliceLtProp (a :: as) (a :: bs)

private theorem sliceLexLT_eq_true_iff : ∀ (a b : List UInt8),
    sliceLexLT a b = true ↔ SliceLtProp a b := by
  intro a
  induction a with
  | nil =>
      intro b
      cases b with
      | nil => constructor <;> intro h <;> cases h
      | cons y ys =>
          constructor
          · intro _; exact SliceLtProp.nil
          · intro _; rfl
  | cons x xs ih =>
      intro b
      cases b with
      | nil =>
          constructor
          · intro h; cases h
          · intro h; cases h
      | cons y ys =>
          by_cases hlt : x < y
          · have htrue : sliceLexLT (x :: xs) (y :: ys) = true := by
              simp [sliceLexLT, hlt]
            constructor
            · intro _; exact SliceLtProp.head hlt
            · intro _; exact htrue
          · by_cases hgt : y < x
            · have hfalse : sliceLexLT (x :: xs) (y :: ys) = false := by
                simp [sliceLexLT, hlt, hgt]
              constructor
              · intro h; rw [hfalse] at h; cases h
              · intro h; cases h with
                | head h' => exact absurd h' hlt
                | tail _ => exact absurd hgt (uint8_not_lt_self x)
            · have heq : x = y := uint8_eq_of_not_lt hlt hgt
              subst heq
              have hsimp : sliceLexLT (x :: xs) (x :: ys) =
                  sliceLexLT xs ys := by
                simp [sliceLexLT, uint8_not_lt_self]
              rw [hsimp]
              constructor
              · intro h; exact SliceLtProp.tail ((ih ys).mp h)
              · intro h; cases h with
                | head h' => exact absurd h' (uint8_not_lt_self x)
                | tail h' => exact (ih ys).mpr h'

private theorem SliceLtProp.irrefl : ∀ a : List UInt8, ¬ SliceLtProp a a
  | [], h => by cases h
  | _ :: as, h => by
      cases h with
      | head hlt => exact uint8_not_lt_self _ hlt
      | tail h => exact SliceLtProp.irrefl as h

private theorem SliceLtProp.trans : ∀ {a b c : List UInt8},
    SliceLtProp a b → SliceLtProp b c → SliceLtProp a c := by
  intro a b c h1
  induction h1 generalizing c with
  | nil => intro h2; cases h2 with
    | head _ => exact SliceLtProp.nil
    | tail _ => exact SliceLtProp.nil
  | head hlt => intro h2; cases h2 with
    | head hlt' =>
        exact SliceLtProp.head (by
          rw [UInt8.lt_iff_toNat_lt] at hlt hlt' ⊢
          omega)
    | tail _ => exact SliceLtProp.head hlt
  | tail _ ih => intro h2; cases h2 with
    | head hlt' => exact SliceLtProp.head hlt'
    | tail h' => exact SliceLtProp.tail (ih h')

private theorem SliceLtProp.total : ∀ (a b : List UInt8), a ≠ b →
    SliceLtProp a b ∨ SliceLtProp b a := by
  intro a
  induction a with
  | nil =>
      intro b hne
      cases b with
      | nil => exact absurd rfl hne
      | cons y ys => exact Or.inl SliceLtProp.nil
  | cons x xs ih =>
      intro b hne
      cases b with
      | nil => exact Or.inr SliceLtProp.nil
      | cons y ys =>
          by_cases hlt : x < y
          · exact Or.inl (SliceLtProp.head hlt)
          · by_cases hgt : y < x
            · exact Or.inr (SliceLtProp.head hgt)
            · have heq : x = y := uint8_eq_of_not_lt hlt hgt
              subst heq
              have hne' : xs ≠ ys := by
                intro h; apply hne; rw [h]
              rcases ih ys hne' with h | h
              · exact Or.inl (SliceLtProp.tail h)
              · exact Or.inr (SliceLtProp.tail h)

private theorem sortItemsLessThan_irrefl (a : SortItemObs) :
    sortItemsLessThanSource a a = false := by
  unfold sortItemsLessThanSource
  rw [sliceLessThan_source_eq_lexLT]
  cases h : sliceLexLT a.body a.body with
  | false => rfl
  | true =>
      exact absurd ((sliceLexLT_eq_true_iff _ _).mp h)
        (SliceLtProp.irrefl a.body)

private theorem sortItemsLessThan_trans {a b c : SortItemObs}
    (h1 : sortItemsLessThanSource a b = true)
    (h2 : sortItemsLessThanSource b c = true) :
    sortItemsLessThanSource a c = true := by
  unfold sortItemsLessThanSource at *
  rw [sliceLessThan_source_eq_lexLT] at *
  exact (sliceLexLT_eq_true_iff _ _).mpr
    (SliceLtProp.trans ((sliceLexLT_eq_true_iff _ _).mp h1)
      ((sliceLexLT_eq_true_iff _ _).mp h2))

private theorem sortItemsLessThan_true_ne {x y : SortItemObs}
    (h : sortItemsLessThanSource x y = true) : x.body ≠ y.body := by
  intro hEq
  unfold sortItemsLessThanSource at h
  rw [hEq, sliceLessThan_source_eq_lexLT] at h
  cases h' : sliceLexLT y.body y.body with
  | false => rw [h'] at h; cases h
  | true =>
      exact absurd ((sliceLexLT_eq_true_iff _ _).mp h')
        (SliceLtProp.irrefl y.body)

private theorem sortItemsLessThan_total {x y : SortItemObs}
    (h : sortItemsLessThanSource x y = false) (hne : x.body ≠ y.body) :
    sortItemsLessThanSource y x = true := by
  unfold sortItemsLessThanSource at *
  rw [sliceLessThan_source_eq_lexLT] at *
  rcases SliceLtProp.total x.body y.body hne with hlt | hgt
  · have ht : sliceLexLT x.body y.body = true :=
      (sliceLexLT_eq_true_iff _ _).mpr hlt
    rw [h] at ht
    cases ht
  · exact (sliceLexLT_eq_true_iff _ _).mpr hgt

/-- The stable insertion sort modeling `std.mem.sort` under the comparator:
insert `p` before the first existing item not strictly less than `p`, keeping
equal-key elements in input order under the right fold. -/
def sortItemInsert (p : SortItemObs) : List SortItemObs → List SortItemObs
  | [] => [p]
  | q :: qs =>
      if sortItemsLessThanSource q p = true then q :: sortItemInsert p qs
      else p :: q :: qs

def sortItemsSpec : List SortItemObs → List SortItemObs
  | [] => []
  | p :: ps => sortItemInsert p (sortItemsSpec ps)

/-- The pairwise item order relation: no later item is strictly less than an
earlier one. -/
def ItemRel (a b : SortItemObs) : Prop :=
  sortItemsLessThanSource b a = false

/-- Key-order predicate: the item list is pairwise in comparator order. -/
def SortedItemsSorted (items : List SortItemObs) : Prop :=
  items.Pairwise ItemRel

private theorem sortItemInsert_perm (p : SortItemObs)
    (qs : List SortItemObs) :
    (sortItemInsert p qs).Perm (p :: qs) := by
  induction qs with
  | nil => exact List.Perm.refl _
  | cons q qs ih =>
      cases hlt : sortItemsLessThanSource q p with
      | true =>
          simp only [sortItemInsert, hlt, if_true]
          exact (List.Perm.cons q ih).trans (List.Perm.swap p q qs)
      | false => simp [sortItemInsert, hlt]

private theorem mem_sortItemInsert {p z : SortItemObs} {qs : List SortItemObs}
    (h : z ∈ sortItemInsert p qs) : z = p ∨ z ∈ qs := by
  have h' : z ∈ p :: qs := List.Perm.subset (sortItemInsert_perm p qs) h
  simpa using h'

private theorem sortItemInsert_sorted (p : SortItemObs) :
    ∀ qs : List SortItemObs,
      SortedItemsSorted qs → SortedItemsSorted (sortItemInsert p qs) := by
  intro qs
  induction qs with
  | nil =>
      intro _
      simp [SortedItemsSorted, sortItemInsert]
  | cons q qs ih =>
      intro hqs
      have hqsP : (q :: qs).Pairwise ItemRel := hqs
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hqsP
      cases hlt : sortItemsLessThanSource q p with
      | true =>
          simp only [sortItemInsert, hlt]
          change (q :: sortItemInsert p qs).Pairwise ItemRel
          rw [List.pairwise_cons]
          refine ⟨?_, ih htail⟩
          intro z hz
          change sortItemsLessThanSource z q = false
          rcases mem_sortItemInsert hz with heq | hz'
          · rw [heq]
            change sortItemsLessThanSource p q = false
            cases hpq : sortItemsLessThanSource p q with
            | false => rfl
            | true =>
                have hqq := sortItemsLessThan_trans hlt hpq
                rw [sortItemsLessThan_irrefl q] at hqq
                cases hqq
          · exact hhead z hz'
      | false =>
          simp only [sortItemInsert, hlt]
          change (p :: q :: qs).Pairwise ItemRel
          rw [List.pairwise_cons]
          refine ⟨?_, hqsP⟩
          intro z hz
          change sortItemsLessThanSource z p = false
          rcases List.mem_cons.mp hz with heq | hz'
          · rw [heq]
            exact hlt
          · have hzq : sortItemsLessThanSource z q = false := hhead z hz'
            by_cases hzb_eq : z.body = q.body
            · have hzp : sortItemsLessThanSource z p =
                  sortItemsLessThanSource q p := by
                unfold sortItemsLessThanSource
                rw [hzb_eq]
              rw [hzp]; exact hlt
            · cases hzp : sortItemsLessThanSource z p with
              | false => rfl
              | true =>
                  have hqz := sortItemsLessThan_total hzq hzb_eq
                  have hqp_t := sortItemsLessThan_trans hqz hzp
                  rw [hlt] at hqp_t
                  cases hqp_t

private theorem sortItemInsert_filter (p : SortItemObs) (qs : List SortItemObs)
    (k : List UInt8) :
    (sortItemInsert p qs).filter (fun i => i.body = k) =
      if p.body = k then p :: qs.filter (fun i => i.body = k)
      else qs.filter (fun i => i.body = k) := by
  induction qs with
  | nil =>
      by_cases hp : p.body = k <;> simp [sortItemInsert, hp]
  | cons q qs ih =>
      cases hqp : sortItemsLessThanSource q p with
      | false =>
          by_cases hp : p.body = k <;>
            simp [sortItemInsert, hqp, hp]
      | true =>
          have hne : q.body ≠ p.body := sortItemsLessThan_true_ne hqp
          by_cases hp : p.body = k
          · have hqk : q.body ≠ k := by
              intro h; exact hne (by rw [h, hp])
            simp [sortItemInsert, hqp, hp, hqk]
            rw [ih]
            simp [hp]
          · by_cases hqk : q.body = k
            · simp [sortItemInsert, hqp, hp, hqk]
              rw [ih]
              simp [hp]
            · simp [sortItemInsert, hqp, hp, hqk]
              rw [ih]
              simp [hp]

/-- Equal-key elements keep their input order under `sortItemsSpec`: for every
key body, filtering input and output by that body gives identical lists. -/
def StableItems (input output : List SortItemObs) : Prop :=
  ∀ k : List UInt8,
    input.filter (fun i => i.body = k) =
      output.filter (fun i => i.body = k)

theorem sortItemsSpec_stable (items : List SortItemObs) :
    StableItems items (sortItemsSpec items) := by
  intro k
  induction items with
  | nil => simp [sortItemsSpec]
  | cons p ps ih =>
      simp only [sortItemsSpec, List.filter_cons]
      rw [sortItemInsert_filter]
      by_cases hp : p.body = k
      · simp [hp, ih]
      · simp [hp, ih]

theorem sortItemsSpec_perm (items : List SortItemObs) :
    (sortItemsSpec items).Perm items := by
  induction items with
  | nil => exact List.Perm.refl _
  | cons p ps ih =>
      simp only [sortItemsSpec]
      exact (sortItemInsert_perm p (sortItemsSpec ps)).trans
        (List.Perm.cons p ih)

theorem sortItemsSpec_sorted (items : List SortItemObs) :
    SortedItemsSorted (sortItemsSpec items) := by
  induction items with
  | nil => simp [sortItemsSpec, SortedItemsSorted]
  | cons p ps ih =>
      simp only [sortItemsSpec]
      exact sortItemInsert_sorted p (sortItemsSpec ps) ih

/-- The source's adjacent-order pre-scan: `true` when no adjacent pair
`(items[i-1], items[i])` is strictly descending by the comparator. -/
def sortedItemsPreScan : List SortItemObs → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      if sortItemsLessThanSource b a then false
      else sortedItemsPreScan (b :: rest)

private theorem sortedItemsPreScan_sound : ∀ items : List SortItemObs,
    sortedItemsPreScan items = true → SortedItemsSorted items := by
  intro items
  induction items with
  | nil =>
      intro _
      change ([] : List SortItemObs).Pairwise ItemRel
      exact List.Pairwise.nil
  | cons a rest ih =>
      cases rest with
      | nil =>
          intro _
          change ([a] : List SortItemObs).Pairwise ItemRel
          simp [List.Pairwise]
      | cons b tail =>
          intro h
          unfold sortedItemsPreScan at h
          cases hba : sortItemsLessThanSource b a with
          | true => simp [hba] at h
          | false =>
              simp only [hba, Bool.false_eq_true, if_false] at h
              have htail := ih h
              have htailP : (b :: tail).Pairwise ItemRel := htail
              obtain ⟨hhead, _⟩ := List.pairwise_cons.mp htailP
              change (a :: b :: tail).Pairwise ItemRel
              rw [List.pairwise_cons]
              refine ⟨?_, htailP⟩
              intro z hz
              change sortItemsLessThanSource z a = false
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hba
              · have hzb : sortItemsLessThanSource z b = false := hhead z hz'
                by_cases hzb_eq : z.body = b.body
                · have hza : sortItemsLessThanSource z a =
                      sortItemsLessThanSource b a := by
                    unfold sortItemsLessThanSource
                    rw [hzb_eq]
                  rw [hza]; exact hba
                · cases hza : sortItemsLessThanSource z a with
                  | false => rfl
                  | true =>
                      have hbz := sortItemsLessThan_total hzb hzb_eq
                      have hba_t := sortItemsLessThan_trans hbz hza
                      rw [hba] at hba_t
                      cases hba_t

/-- Abstract observations for `encodeSortedItems`. -/
structure SortedItemsObs where
  items : List SortItemObs
  indent2 : Bool
  writeIndented : List UInt8 → Nat → Except SourceError Unit
  writeCompact : List UInt8 → Nat → Except SourceError Unit
  endObject : Except SourceError Unit

/-- Observable result of `encodeSortedItems`, including whether the sort was
invoked, the emitted order and count, and the end-object call. -/
structure SortedItemsOutcome where
  result : Except SourceError Unit
  sortedInput : Bool
  sortCalled : Bool
  emittedItems : List SortItemObs
  emitted : Nat
  endCalled : Bool
  indentUsed : Bool
  incRefs : List Nat
  decRefs : List Nat
deriving Repr

/-! ## Model -/

structure SortedItemsEmitResult where
  result : Except SourceError Unit
  endCalled : Bool
  emitted : Nat
deriving Repr

def sortedItemsEmit (o : SortedItemsObs) (indent : Bool) :
    Nat → List SortItemObs → SortedItemsEmitResult
  | n, [] => { result := o.endObject, endCalled := true, emitted := n }
  | n, item :: rest =>
      match (if indent then o.writeIndented item.body item.value
             else o.writeCompact item.body item.value) with
      | .error e => { result := .error e, endCalled := false, emitted := n }
      | .ok () => sortedItemsEmit o indent (n + 1) rest

/-- Exact branch model of `encodeSortedItems`. -/
def encodeSortedItemsSource (o : SortedItemsObs) : SortedItemsOutcome :=
  let ordered := if sortedItemsPreScan o.items then o.items else sortItemsSpec o.items
  let em := sortedItemsEmit o o.indent2 0 ordered
  { result := em.result,
    sortedInput := sortedItemsPreScan o.items,
    sortCalled := !sortedItemsPreScan o.items,
    emittedItems := ordered,
    emitted := em.emitted,
    endCalled := em.endCalled,
    indentUsed := o.indent2,
    incRefs := [],
    decRefs := [] }

theorem encodeSortedItems_source_denotation (o : SortedItemsObs) :
    encodeSortedItemsSource o =
      (let ordered := if sortedItemsPreScan o.items then o.items else sortItemsSpec o.items
       let em := sortedItemsEmit o o.indent2 0 ordered
       { result := em.result,
         sortedInput := sortedItemsPreScan o.items,
         sortCalled := !sortedItemsPreScan o.items,
         emittedItems := ordered,
         emitted := em.emitted,
         endCalled := em.endCalled,
         indentUsed := o.indent2,
         incRefs := [],
         decRefs := [] }) := by
  rfl

/-- `encodeSortedItems` neither retains nor releases any Python reference. -/
theorem encodeSortedItems_no_refcount_ops (o : SortedItemsObs) :
    (encodeSortedItemsSource o).incRefs = [] ∧
      (encodeSortedItemsSource o).decRefs = [] := by
  simp [encodeSortedItemsSource]

/-- An already-ordered input skips the sort call and emits the input list in
order. -/
theorem encodeSortedItems_sorted_input (o : SortedItemsObs)
    (h : sortedItemsPreScan o.items = true) :
    (encodeSortedItemsSource o).sortedInput = true ∧
      (encodeSortedItemsSource o).sortCalled = false ∧
      (encodeSortedItemsSource o).emittedItems = o.items := by
  simp [encodeSortedItemsSource, h]

/-- A descending adjacent pair invokes the stable insertion-sort model and
emits its sorted order. -/
theorem encodeSortedItems_unsorted_input (o : SortedItemsObs)
    (h : sortedItemsPreScan o.items = false) :
    (encodeSortedItemsSource o).sortedInput = false ∧
      (encodeSortedItemsSource o).sortCalled = true ∧
      (encodeSortedItemsSource o).emittedItems = sortItemsSpec o.items := by
  simp [encodeSortedItemsSource, h]

/-- The emitted item order is always a permutation of the input items. -/
theorem encodeSortedItems_emitted_perm (o : SortedItemsObs) :
    List.Perm o.items (encodeSortedItemsSource o).emittedItems := by
  unfold encodeSortedItemsSource
  dsimp only
  cases h : sortedItemsPreScan o.items with
  | true => simp [h]
  | false => simp [h, List.Perm.symm (sortItemsSpec_perm o.items)]

/-- The emitted item order is sorted by the pinned comparator. -/
theorem encodeSortedItems_emitted_sorted (o : SortedItemsObs) :
    SortedItemsSorted (encodeSortedItemsSource o).emittedItems := by
  unfold encodeSortedItemsSource
  dsimp only
  cases h : sortedItemsPreScan o.items with
  | true =>
      simp only [h, if_true]
      exact sortedItemsPreScan_sound o.items h
  | false =>
      simp only [h, Bool.false_eq_true, if_false]
      exact sortItemsSpec_sorted o.items

private theorem sortedItemsEmit_no_end_on_error (o : SortedItemsObs)
    (indent : Bool) (e : SourceError) :
    ∀ (n : Nat) (l : List SortItemObs),
      o.endObject = .ok () →
      (sortedItemsEmit o indent n l).result = .error e →
      (sortedItemsEmit o indent n l).endCalled = false := by
  intro n l
  induction l generalizing n with
  | nil =>
      intro hend hem
      simp [sortedItemsEmit, hend] at hem
  | cons item rest ih =>
      intro hend hem
      cases hw : (if indent then o.writeIndented item.body item.value
                  else o.writeCompact item.body item.value) with
      | error err => simp [sortedItemsEmit, hw]
      | ok _ =>
          simp [sortedItemsEmit, hw] at hem ⊢
          exact ih (n + 1) hend hem

/-- When `endObject` succeeds, an emission error never calls it and reports
`endCalled = false`. -/
theorem encodeSortedItems_no_end_on_error (o : SortedItemsObs)
    (e : SourceError)
    (hend : o.endObject = .ok ())
    (hem : (encodeSortedItemsSource o).result = .error e) :
    (encodeSortedItemsSource o).endCalled = false := by
  unfold encodeSortedItemsSource at hem ⊢
  dsimp only at hem ⊢
  apply sortedItemsEmit_no_end_on_error o o.indent2 e 0 _
    hend hem

private theorem sortedItemsEmit_ok_spec (o : SortedItemsObs)
    (indent : Bool) :
    ∀ (n : Nat) (l : List SortItemObs),
      o.endObject = .ok () →
      (sortedItemsEmit o indent n l).result = .ok () →
      (sortedItemsEmit o indent n l).endCalled = true ∧
      (sortedItemsEmit o indent n l).emitted = n + l.length := by
  intro n l
  induction l generalizing n with
  | nil =>
      intro hend hok
      simp [sortedItemsEmit, hend]
  | cons item rest ih =>
      intro hend hok
      cases hw : (if indent then o.writeIndented item.body item.value
                  else o.writeCompact item.body item.value) with
      | error err => simp [sortedItemsEmit, hw] at hok
      | ok _ =>
          simp only [sortedItemsEmit, hw] at hok ⊢
          obtain ⟨hcall, hem⟩ := ih (n + 1) hend hok
          refine ⟨hcall, ?_⟩
          rw [hem]
          ac_rfl

/-- A successful sorted-item emission writes every item in order and then calls
`endObjectAt`. -/
theorem encodeSortedItems_ok_emits_all (o : SortedItemsObs)
    (hok : (encodeSortedItemsSource o).result = .ok ())
    (hend : o.endObject = .ok ()) :
    (encodeSortedItemsSource o).emitted = (encodeSortedItemsSource o).emittedItems.length ∧
      (encodeSortedItemsSource o).endCalled = true := by
  unfold encodeSortedItemsSource at hok ⊢
  dsimp only at hok ⊢
  let ordered := if sortedItemsPreScan o.items then o.items else sortItemsSpec o.items
  have hspec := sortedItemsEmit_ok_spec o o.indent2 0 ordered hend hok
  refine ⟨?_, hspec.1⟩
  rw [hspec.2]
  simp [ordered]

/-! ## Non-vacuity witnesses -/

private theorem sorted_slice_97_98 :
    sliceLessThanSource [97] [98] = true := by decide

private theorem sorted_slice_98_97 :
    sliceLessThanSource [98] [97] = false := by decide

private theorem sorted_slice_97_97 :
    sliceLessThanSource [97] [97] = false := by decide

private def sortItemA : SortItemObs :=
  { body := [97], value := 10, owned := some 7 }

private def sortItemB : SortItemObs :=
  { body := [98], value := 20, owned := none }

private def sortItemA2 : SortItemObs :=
  { body := [97], value := 30, owned := some 8 }

private def okSortedWrite : List UInt8 → Nat → Except SourceError Unit :=
  fun _ _ => .ok ()

theorem witness_encodeSortedItems :
    let base : SortedItemsObs :=
      { items := [sortItemA, sortItemB],
        indent2 := false,
        writeIndented := okSortedWrite,
        writeCompact := okSortedWrite,
        endObject := .ok () }
    let indented := { base with indent2 := true }
    let unsorted : SortedItemsObs :=
      { base with items := [sortItemB, sortItemA] }
    let failing : SortedItemsObs :=
      { base with writeCompact := fun body _ =>
          if body = [98] then .error .depthExceeded else .ok () }
    let endFails : SortedItemsObs :=
      { base with endObject := .error .pyFailure }
    let tie : SortedItemsObs :=
      { base with items := [sortItemB, sortItemA, sortItemA2] }
    (encodeSortedItemsSource base).result = .ok () ∧
      (encodeSortedItemsSource base).sortCalled = false ∧
      (encodeSortedItemsSource base).emitted = 2 ∧
      (encodeSortedItemsSource base).emittedItems = [sortItemA, sortItemB] ∧
      (encodeSortedItemsSource base).endCalled = true ∧
      (encodeSortedItemsSource base).indentUsed = false ∧
      (encodeSortedItemsSource base).incRefs = [] ∧
      (encodeSortedItemsSource base).decRefs = [] ∧
      (encodeSortedItemsSource base).sortedInput = true ∧
      (encodeSortedItemsSource indented).indentUsed = true ∧
      (encodeSortedItemsSource indented).result = .ok () ∧
      (encodeSortedItemsSource unsorted).sortedInput = false ∧
      (encodeSortedItemsSource unsorted).sortCalled = true ∧
      (encodeSortedItemsSource unsorted).emittedItems = [sortItemA, sortItemB] ∧
      (encodeSortedItemsSource unsorted).emitted = 2 ∧
      (encodeSortedItemsSource failing).result = .error .depthExceeded ∧
      (encodeSortedItemsSource failing).emitted = 1 ∧
      (encodeSortedItemsSource failing).endCalled = false ∧
      (encodeSortedItemsSource endFails).result = .error .pyFailure ∧
      (encodeSortedItemsSource endFails).endCalled = true ∧
      (encodeSortedItemsSource tie).result = .ok () ∧
      (encodeSortedItemsSource tie).sortCalled = true ∧
      (encodeSortedItemsSource tie).emitted = 3 ∧
      (encodeSortedItemsSource tie).emittedItems =
        [sortItemA, sortItemA2, sortItemB] ∧
      (encodeSortedItemsSource tie).emittedItems.map (fun i => i.value) =
        [10, 30, 20] := by
  simp [encodeSortedItemsSource, sortedItemsEmit, sortedItemsPreScan,
    sortItemsSpec, sortItemInsert, sortItemsLessThanSource, sortItemA,
    sortItemA2, sortItemB, okSortedWrite, sorted_slice_97_98,
    sorted_slice_98_97, sorted_slice_97_97]

#print axioms encodeSortedItems_pin_shape
#print axioms encodeSortedItems_source_denotation
#print axioms encodeSortedItems_no_refcount_ops
#print axioms encodeSortedItems_sorted_input
#print axioms encodeSortedItems_unsorted_input
#print axioms encodeSortedItems_emitted_perm
#print axioms encodeSortedItems_emitted_sorted
#print axioms encodeSortedItems_no_end_on_error
#print axioms sortItemsSpec_perm
#print axioms sortItemsSpec_sorted
#print axioms sortItemsSpec_stable
#print axioms encodeSortedItems_ok_emits_all
#print axioms witness_encodeSortedItems

end Zjson.Theory.ZigSubset.Encoder
