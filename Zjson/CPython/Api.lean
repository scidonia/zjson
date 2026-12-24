/-
Per-call contracts for the CPython C-API surface the Zig translation units call,
the allocation operation the copy/codec paths need, the model's payload and
denotation vocabulary, and the contract-level consequences over the reference
discipline.

The call framework is deliberately small: an argument is an object reference or
a machine scalar, a result is null, a reference, a scalar, a float or a raw
pointer.  A contract relates the pre-state to either a successful
result/out-parameter list or an error outcome: the error path relates
`(s, a, r, out, e, t)`, states the result and out slots the C function leaves,
and binds `e` to the exact raised error rather than leaving it unconstrained.  `Env` carries the measured
layout and probe state the layout-dependent contracts are conditional on; the
hypothesis of such a contract is the named `Assumptions`/`Consistent`/`Holds`
proposition, never `True`.

Out-parameter values are the post's `List Arg` (empty where the C function
writes none).  A contract's `postErr` relates `(s, a, r, out, e, t)`: it states
the result and out slots the C function leaves on failure and binds `e` to the
exact raised error (`e = ⟨cls, message, value, traceback⟩ ∧ t = s.raise e`), so
neither the result nor the exception is left unconstrained.

The semantic table covers exactly the 56 symbols of the C1 census, in census
order, and reproduces the 26 C1 surface shapes byte-for-byte.  The consequence
theorems at the end specialize the table's posts to the C2 ownership laws.
-/
import Zjson.CPython.Contract
import Zjson.CPython.Layout
import Zjson.CPython.Exception
import Zjson.CPython.Ownership
import Zjson.CPython.BufferProtocol

set_option autoImplicit false

namespace Zjson.CPython

open LeanLLVM.JSON

/-! ### Call framework -/

/-- One argument: an object reference (with C `NULL` as `none`) or a scalar. -/
inductive Arg where
  | obj (o : Option ObjId)
  | num (n : Int)
deriving Repr, DecidableEq

/-- A call's argument list, in declaration order. -/
abbrev Args := List Arg

/-- One call's result: `NULL`, a new reference, a borrowed reference, a scalar,
a float, or a raw C pointer. -/
inductive ApiResult where
  | null
  | newRef (o : ObjId)
  | borrow (o : ObjId)
  | int (n : Int)
  | fp (f : Float)
  | raw (p : Nat)
deriving Repr, DecidableEq

/-- The measured ABI/probe state the contracts are conditional on. -/
structure Env where
  layout : CpythonLayout
  unicodeProbe : UnicodeProbe
  unicodeOk : unicodeProbe.Consistent layout.unicode
  longProbe : LongProbe
  longOk : longProbe.Consistent layout.long
  bytesResizeReady : Bool
  privateLinked : Bool

/-- One call contract: the C shape, the layout/probe hypothesis, and the
pre/post relations over invocations. -/
structure Contract where
  shape : ApiShape
  hyp : Prop
  pre : Invocation → Args → Prop
  postOk : Invocation → Args → ApiResult → List Arg → Invocation → Prop
  postErr : Invocation → Args → ApiResult → List Arg → PyErr → Invocation → Prop

/-- A contract applies to a call when its hypothesis and pre-state hold. -/
def Contract.Admits (c : Contract) (s : Invocation) (a : Args) : Prop :=
  c.hyp ∧ c.pre s a

/-! ### Allocation -/

/-- Append a fresh cell with observed count one and take the owned reference. -/
def Invocation.alloc (s : Invocation) (o : ObjId) (obj : PyObject) : Invocation :=
  { heap := s.heap ++ [(o, { obj := obj, refcnt := 1, immortal := false })]
    owned := o :: s.owned, borrowed := s.borrowed, err := s.err,
    buffers := s.buffers }

/-- The successful allocation post: a fresh id absent from the heap and both
reference sets, related to the new state by `alloc`. -/
def AllocPost (s : Invocation) (k : PyObject) (r : ApiResult) (t : Invocation) : Prop :=
  ∃ o, r = .newRef o ∧ o ∉ s.heap.objects ∧ o ∉ s.owned ∧ o ∉ s.borrowed ∧
       t = s.alloc o k

theorem Heap.lookup_append_of_some {h : Heap} {x : ObjId} {e : HeapObject}
    (hl : h.lookup x = some e) (p : ObjId × HeapObject) :
    (h ++ [p]).lookup x = some e := by
  induction h with
  | nil => simp [Heap.lookup] at hl
  | cons c rest ih =>
      obtain ⟨i, e'⟩ := c
      simp only [List.cons_append, Heap.lookup] at hl ⊢
      by_cases hix : i = x
      · rw [if_pos hix] at hl ⊢
        exact hl
      · rw [if_neg hix] at hl ⊢
        exact ih hl

theorem Heap.lookup_append_of_none {h : Heap} {x : ObjId}
    (hl : h.lookup x = none) (p : ObjId × HeapObject) :
    (h ++ [p]).lookup x = if x = p.1 then some p.2 else none := by
  induction h with
  | nil =>
      simp [Heap.lookup, eq_comm] at hl ⊢
  | cons c rest ih =>
      obtain ⟨i, e'⟩ := c
      simp only [List.cons_append, Heap.lookup] at hl ⊢
      by_cases hix : i = x
      · rw [if_pos hix] at hl
        exact absurd hl (by simp)
      · rw [if_neg hix] at hl ⊢
        exact ih hl

theorem Heap.lookup_eq_none_of_not_mem_objects {h : Heap} {o : ObjId}
    (hmiss : o ∉ h.objects) : h.lookup o = none := by
  cases hl : h.lookup o with
  | none => rfl
  | some e =>
      exact absurd (List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hl)) hmiss

theorem Heap.objects_append (h : Heap) (p : ObjId × HeapObject) :
    (h ++ [p]).objects = h.objects ++ [p.1] := by
  simp [Heap.objects]

theorem Heap.edgeCount_append_of_children_nil {h : Heap} {p : ObjId × HeapObject}
    (hc : p.2.obj.children = []) (x : ObjId) :
    (h ++ [p]).edgeCount x = h.edgeCount x := by
  unfold Heap.edgeCount
  rw [List.map_append, List.sum_append]
  simp [hc]

theorem Invocation.alloc_owned (s : Invocation) (o : ObjId) (obj : PyObject) :
    (s.alloc o obj).owned = o :: s.owned := rfl

theorem Invocation.alloc_live_self {s : Invocation} {o : ObjId} {obj : PyObject}
    (hmiss : o ∉ s.heap.objects) : (s.alloc o obj).heap.live o = true := by
  unfold Invocation.alloc Heap.live
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hmiss)]
  simp

theorem Invocation.alloc_live_of_ne {s : Invocation} {o x : ObjId} {obj : PyObject}
    (hne : x ≠ o) : (s.alloc o obj).heap.live x = s.heap.live x := by
  unfold Invocation.alloc Heap.live
  cases hl : s.heap.lookup x with
  | some e =>
      rw [Heap.lookup_append_of_some hl]
  | none =>
      rw [Heap.lookup_append_of_none hl]
      simp [hne]

theorem Heap.keyEqualB_append_of_ne {h : Heap} {p : ObjId × HeapObject} {a b : ObjId}
    (ha : a ≠ p.1) (hb : b ≠ p.1) :
    (h ++ [p]).keyEqualB a b = h.keyEqualB a b := by
  unfold Heap.keyEqualB
  have hla : (h ++ [p]).lookup a = h.lookup a := by
    cases hl : h.lookup a with
    | some e => rw [Heap.lookup_append_of_some hl]
    | none => rw [Heap.lookup_append_of_none hl]; simp [ha]
  have hlb : (h ++ [p]).lookup b = h.lookup b := by
    cases hl : h.lookup b with
    | some e => rw [Heap.lookup_append_of_some hl]
    | none => rw [Heap.lookup_append_of_none hl]; simp [hb]
  rw [hla, hlb]

/-- Allocating a payload with no children and no dict entries, distinct from
the three singletons, preserves the heap invariant. -/
theorem alloc_wellFormed {S : Singletons} {s : Invocation} {o : ObjId} {obj : PyObject}
    (hwf : Heap.WellFormed S s.heap)
    (hfresh : o ∉ s.heap.objects) (hown : o ∉ s.owned) (hbor : o ∉ s.borrowed)
    (hobj : obj.wellFormed) (hch : obj.children = []) (hde : obj.dictEntries = [])
    (hne : obj ≠ .none) (htrue : obj ≠ .bool true) (hfalse : obj ≠ .bool false) :
    Heap.WellFormed S (s.alloc o obj).heap := by
  obtain ⟨hdist, hnod, hwfB, hpos, hn, htr, hfa, hnone, htrue', hfalse',
    hchild, hdict, hkey, hkeys⟩ := hwf
  have hobjB : obj.wellFormedB = true := hobj
  have hnod' : ((s.heap ++ [(o, ({ obj := obj, refcnt := 1, immortal := false } : HeapObject))]).objects).Nodup := by
    rw [Heap.objects_append]
    refine List.nodup_append.mpr ⟨hnod, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact fun hab => hfresh (hab ▸ ha)
  have hnone_some : ∃ e, s.heap.lookup S.none = some e ∧ e.obj = .none ∧
      e.immortal = true := by
    cases hl : s.heap.lookup S.none with
    | none => simp [Heap.singletonShape, hl] at hn
    | some e => simp [Heap.singletonShape, hl] at hn; exact ⟨e, rfl, hn.1, hn.2⟩
  obtain ⟨en, hln, hkn, himn⟩ := hnone_some
  have htrue_some : ∃ e, s.heap.lookup S.true = some e ∧ e.obj = .bool true ∧
      e.immortal = true := by
    cases hl : s.heap.lookup S.true with
    | none => simp [Heap.singletonShape, hl] at htr
    | some e => simp [Heap.singletonShape, hl] at htr; exact ⟨e, rfl, htr.1, htr.2⟩
  obtain ⟨et, hlt, hkt, himt⟩ := htrue_some
  have hfalse_some : ∃ e, s.heap.lookup S.false = some e ∧ e.obj = .bool false ∧
      e.immortal = true := by
    cases hl : s.heap.lookup S.false with
    | none => simp [Heap.singletonShape, hl] at hfa
    | some e => simp [Heap.singletonShape, hl] at hfa; exact ⟨e, rfl, hfa.1, hfa.2⟩
  obtain ⟨ef, hlf, hkf, himf⟩ := hfalse_some
  have hmem_none : S.none ∈ s.heap.objects :=
    List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hln)
  have hmem_true : S.true ∈ s.heap.objects :=
    List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hlt)
  have hmem_false : S.false ∈ s.heap.objects :=
    List.mem_map_of_mem (f := fun c => c.1) (Heap.mem_of_lookup hlf)
  refine ⟨hdist, hnod', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Invocation.alloc, List.all_append]
    simp [hobjB, hwfB]
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    exact ⟨hpos, by simp⟩
  · rw [Invocation.alloc]
    unfold Heap.singletonShape
    rw [Heap.lookup_append_of_some hln]
    exact ⟨hkn, himn⟩
  · rw [Invocation.alloc]
    unfold Heap.singletonShape
    rw [Heap.lookup_append_of_some hlt]
    exact ⟨hkt, himt⟩
  · rw [Invocation.alloc]
    unfold Heap.singletonShape
    rw [Heap.lookup_append_of_some hlf]
    exact ⟨hkf, himf⟩
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    refine ⟨hnone, ?_⟩
    simp [hne]
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    refine ⟨htrue', ?_⟩
    simp [htrue]
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    refine ⟨hfalse', ?_⟩
    simp [hfalse]
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      rw [List.all_eq_true]
      intro c hc
      have hcl := List.all_eq_true.mp (List.all_eq_true.mp hchild e he) c hc
      have hco : c ≠ o := by
        intro h
        subst h
        unfold Heap.live at hcl
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hcl
        simp at hcl
      change (s.alloc o obj).heap.live c = true
      rw [Invocation.alloc_live_of_ne hco]
      exact hcl
    · rw [List.all_eq_true]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      simp [hch]
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      rw [List.all_eq_true]
      intro q hq
      have hdl := List.all_eq_true.mp (List.all_eq_true.mp hdict e he) q hq
      have hdl' := hdl
      rw [Bool.and_eq_true_iff] at hdl'
      have h1 : q.1 ≠ o := by
        intro h
        subst h
        unfold Heap.live at hdl'
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hdl'
        simp at hdl'
      have h2 : q.2 ≠ o := by
        intro h
        subst h
        unfold Heap.live at hdl'
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hdl'
        simp at hdl'
      change ((s.alloc o obj).heap.live q.1 && (s.alloc o obj).heap.live q.2) = true
      rw [Invocation.alloc_live_of_ne h1, Invocation.alloc_live_of_ne h2]
      exact hdl
    · rw [List.all_eq_true]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      simp [hde]
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    exact ⟨hkey, by simp [hde]⟩
  · rw [Invocation.alloc, List.all_append, Bool.and_eq_true_iff]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      have hds := List.all_eq_true.mp hkeys e he
      have hdl := List.all_eq_true.mp (List.all_eq_true.mp hdict e he)
      rw [Heap.keysDistinct_eq_fst] at hds ⊢
      rw [List.all_eq_true] at hds ⊢
      intro a ha
      have hd1 := hds a ha
      rw [List.all_eq_true] at hd1 ⊢
      intro b hb
      have hd2 := hd1 b hb
      obtain ⟨qa, hqa, hqa1⟩ := List.mem_map.mp ha
      obtain ⟨qb, hqb, hqb1⟩ := List.mem_map.mp hb
      have hla := hdl qa hqa
      have hlb := hdl qb hqb
      rw [Bool.and_eq_true_iff] at hla hlb
      have hao : a ≠ o := by
        rw [← hqa1]
        intro h
        subst h
        unfold Heap.live at hla
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hla
        simp at hla
      have hbo : b ≠ o := by
        rw [← hqb1]
        intro h
        subst h
        unfold Heap.live at hlb
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlb
        simp at hlb
      change (if a = b then true else
        ((s.heap ++ [(o, ({ obj := obj, refcnt := 1, immortal := false } : HeapObject))]).keyEqualB a b) == false) = true
      rw [Heap.keyEqualB_append_of_ne hao hbo]
      exact hd2
    · rw [List.all_eq_true]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      dsimp only
      rw [hde]
      rfl

/-- Allocating a fresh, childless, non-singleton payload preserves the
reference discipline. -/
theorem alloc_safe {S : Singletons} {s : Invocation} {o : ObjId} {obj : PyObject}
    (hsafe : Invocation.Safe S s)
    (hfresh : o ∉ s.heap.objects) (hown : o ∉ s.owned) (hbor : o ∉ s.borrowed)
    (hobj : obj.wellFormed) (hch : obj.children = []) (hde : obj.dictEntries = [])
    (hne : obj ≠ .none) (htrue : obj ≠ .bool true) (hfalse : obj ≠ .bool false) :
    Invocation.Safe S (s.alloc o obj) := by
  have hwf := hsafe.1
  have hbnd := hsafe.borrow
  have hheapWF := alloc_wellFormed hwf.heap hfresh hown hbor hobj hch hde hne htrue hfalse
  have hedge0 : s.heap.edgeCount o = 0 := by
    cases hzero : s.heap.edgeCount o with
    | zero => rfl
    | succ n =>
        exfalso
        have hpos : 0 < s.heap.edgeCount o := by omega
        have hlive := Heap.live_of_edgeCount_pos hwf.heap hpos
        unfold Heap.live at hlive
        rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
        simp at hlive
  have hcell : obj.children = [] := hch
  refine ⟨⟨hheapWF, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- exception references stay live
    have hs := hwf.exceptionRefsLive
    unfold Invocation.exceptionRefsLive at hs ⊢
    rw [show (s.alloc o obj).err = s.err from rfl]
    cases hse : s.err with
    | none => trivial
    | some e =>
        rw [hse] at hs
        simp only at hs
        constructor
        · cases hv : e.value with
          | none => trivial
          | some x =>
              simp only [hv] at hs ⊢
              have hxo : x ≠ o := by
                intro h
                have hfalse : s.heap.live x = false := by
                  rw [h]
                  unfold Heap.live
                  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh]
                  rfl
                rw [hfalse] at hs
                simp at hs
              rw [Invocation.alloc_live_of_ne hxo]
              exact hs.1
        · cases ht : e.traceback with
          | none => trivial
          | some x =>
              simp only [ht] at hs ⊢
              have hxo : x ≠ o := by
                intro h
                have hfalse : s.heap.live x = false := by
                  rw [h]
                  unfold Heap.live
                  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh]
                  rfl
                rw [hfalse] at hs
                simp at hs
              rw [Invocation.alloc_live_of_ne hxo]
              exact hs.2
  · -- owned references are distinct
    unfold Invocation.alloc
    exact List.nodup_cons.mpr ⟨hown, hwf.owned_nodup⟩
  · -- every owned reference is live
    unfold Invocation.alloc
    rw [List.all_eq_true]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Invocation.alloc_live_self hfresh
    · change (s.alloc o obj).heap.live x = true
      rw [Invocation.alloc_live_of_ne (by intro h; rw [h] at hx; exact hown hx)]
      exact List.all_eq_true.mp hwf.owned_live x hx
  · -- every borrowed reference is live
    rw [List.all_eq_true]
    intro x hx
    have hxo : x ≠ o := by intro h; rw [h] at hx; exact hbor hx
    change (s.alloc o obj).heap.live x = true
    rw [Invocation.alloc_live_of_ne hxo]
    exact List.all_eq_true.mp hwf.borrowed_live x hx
  · -- the lower bound survives; the appended cell contributes one
    rw [Invocation.alloc, List.all_append]
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro e he
      rw [decide_eq_true_eq]
      have hpre := List.all_eq_true.mp hwf.bound e he
      rw [decide_eq_true_eq] at hpre
      change ((s.alloc o obj).referenceCount e.1 ≤ e.2.refcnt ∨ e.2.immortal = true)
      have hne : e.1 ≠ o := by
        intro h
        exact hfresh (h ▸ List.mem_map_of_mem (f := fun c => c.1) he)
      have hrc : (s.alloc o obj).referenceCount e.1 = s.referenceCount e.1 := by
        unfold Invocation.referenceCount
        rw [Invocation.alloc, Heap.edgeCount_append_of_children_nil hcell]
        simp [hne]
      rw [hrc]
      exact hpre
    · rw [List.all_eq_true]
      intro e he
      rw [List.mem_singleton] at he
      subst he
      rw [decide_eq_true_eq]
      left
      change (s.heap ++ [(o, ({ obj := obj, refcnt := 1, immortal := false } : HeapObject))]).edgeCount o +
        (if o ∈ o :: s.owned then 1 else 0) ≤ 1
      rw [Heap.edgeCount_append_of_children_nil hcell, hedge0]
      simp
  · exact hbnd.borrowed_nodup
  · -- borrowed liveness after the heap append
    rw [List.all_eq_true]
    intro x hx
    have hxo : x ≠ o := by intro h; rw [h] at hx; exact hbor hx
    change (s.alloc o obj).heap.live x = true
    rw [Invocation.alloc_live_of_ne hxo]
    exact List.all_eq_true.mp hbnd.borrowed_live x hx
  · -- owned/borrowed disjointness
    unfold Invocation.alloc
    rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbor
    · exact hbnd.not_mem_borrowed_of_mem_owned hx

/-- The successful allocation post composes with the payload conditions to
preserve the reference discipline. -/
theorem allocPost_safe {S : Singletons} {s t : Invocation} {k : PyObject} {r : ApiResult}
    (hsafe : Invocation.Safe S s) (hpost : AllocPost s k r t)
    (hobj : k.wellFormed) (hch : k.children = []) (hde : k.dictEntries = [])
    (hne : k ≠ .none) (htrue : k ≠ .bool true) (hfalse : k ≠ .bool false) :
    Invocation.Safe S t := by
  obtain ⟨o, hr, hfresh, hown, hbor, ht⟩ := hpost
  subst ht
  exact alloc_safe hsafe hfresh hown hbor hobj hch hde hne htrue hfalse

/-! ### Payload and denotation vocabulary -/

/-- Base-2³⁰ digits, little-endian. -/
def PyLong.digitsOf (n : Nat) : List Nat :=
  if n = 0 then [] else n % 2 ^ 30 :: PyLong.digitsOf (n / 2 ^ 30)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

/-- The integer a digit list denotes. -/
def PyLong.digitValue (ds : List Nat) : Nat :=
  ds.foldr (fun d acc => d + 2 ^ 30 * acc) 0

/-- The integer a tagged long denotes. -/
def PyLong.toInt (n : PyLong) : Int :=
  match n.sign with
  | .positive => (PyLong.digitValue n.digits : Int)
  | .negative => -((PyLong.digitValue n.digits : Int))
  | .zero => 0

/-- The unsigned constructor. -/
def PyLong.ofNat (n : Nat) : PyLong :=
  { sign := if n = 0 then .zero else .positive, digits := PyLong.digitsOf n }

/-- The signed constructor. -/
def PyLong.ofInt (v : Int) : PyLong :=
  if 0 ≤ v then PyLong.ofNat v.toNat
  else { sign := .negative, digits := PyLong.digitsOf v.natAbs }

/-- UTF-8 byte width of one code point. -/
def PyStr.codePointWidth (c : Nat) : Nat :=
  if c ≤ 0x7F then 1
  else if c ≤ 0x7FF then 2
  else if c ≤ 0xFFFF then 3
  else 4

/-- UTF-8 byte length of a string. -/
def PyStr.utf8Length (s : PyStr) : Nat :=
  (s.codePoints.map PyStr.codePointWidth).sum

/-- The model's hash of an object.  Agreement with CPython's `Py_hash_t` is a
trust obligation outside this model; only `str`, `bytes` and `int` carry hash
content, and the other constructors get the constant `0`. -/
def PyObject.hashModelB : PyObject → Int
  | .str s => ((s.codePoints.foldl (fun acc c => acc * 31 + c) 0 : Nat) : Int)
  | .bytes b => ((b.data.toList.foldl (fun acc x => acc * 31 + x.toNat) 0 : Nat) : Int)
  | .int n => n.toInt
  | _ => 0

/-- Send the error sentinel `-1` to `-2`, keeping `-1` unique. -/
def hashScalar (h : Int) : Int := if h = -1 then -2 else h

/-- The kinds whose hash content the model claims. -/
@[reducible] def HashModeled (c : Option HeapObject) : Prop :=
  match c with
  | some e => e.obj.kind = .str ∨ e.obj.kind = .bytes ∨ e.obj.kind = .int
  | none => False

/-- The id denotes exactly this object in the invocation's heap. -/
def CellIs (s : Invocation) (o : ObjId) (k : PyObject) : Prop :=
  ∃ c, s.heap.lookup o = some c ∧ c.obj = k

/-- A tuple of one borrowed `bytes` object, the `"S"` parse result. -/
def TupleOfBytes (s : Invocation) (tup b : ObjId) : Prop :=
  ∃ c cb bt, s.heap.lookup tup = some c ∧ c.obj = .tuple [b] ∧
    s.heap.lookup b = some cb ∧ cb.obj = .bytes bt

/-- The buffer-length relation: exact for supported buffer objects (`bytes`,
`bytearray`, `memoryview`), false elsewhere. -/
def BufferLength (s : Invocation) (o : ObjId) (n : Int) : Prop :=
  match s.heap.lookup o with
  | some c => c.obj.bufferLength? = some n
  | none => False

theorem BufferLength_iff {s : Invocation} {o : ObjId} {n : Int} :
    BufferLength s o n ↔
      ∃ c, s.heap.lookup o = some c ∧ c.obj.bufferLength? = some n := by
  unfold BufferLength
  cases hl : s.heap.lookup o with
  | none => simp [hl]
  | some c => simp [hl]

theorem BufferLength_exact {s : Invocation} {o : ObjId} {n m : Int}
    (hn : BufferLength s o n) (hm : BufferLength s o m) : n = m := by
  unfold BufferLength at hn hm
  cases hl : s.heap.lookup o with
  | none => simp [hl] at hn
  | some c =>
      simp only [hl] at hn hm
      exact PyObject.bufferLength?_exact hn hm

/-! ### Additional invocation operations -/

/-- Increment every id in a list, in order. -/
def Heap.incRefAll (h : Heap) (ids : List ObjId) : Heap :=
  ids.foldl (fun h o => h.incRef o) h

/-- Allocate a cell and take the references its children require. -/
def Invocation.allocWithChildren (s : Invocation) (o : ObjId) (obj : PyObject)
    (ch : List ObjId) : Invocation :=
  { heap := (s.heap ++ [(o, ({ obj := obj, refcnt := 1, immortal := false } : HeapObject))]).incRefAll ch
    owned := o :: s.owned, borrowed := s.borrowed, err := s.err,
    buffers := s.buffers }

/-- Take the error slot's references into the owned set and clear the slot. -/
def Invocation.fetch (s : Invocation) : Invocation :=
  { heap := s.heap, owned := s.errRefs ++ s.owned
    borrowed := s.borrowed, err := none, buffers := s.buffers }

/-- Install an error, consuming the stolen type, value and traceback references
from the owned set. -/
def Invocation.restoreFetched (s : Invocation) (ty : Option ObjId) (e : PyErr) :
    Invocation :=
  { heap := s.heap
    owned := s.owned.filter (fun o =>
      decide (ty ≠ some o ∧ e.value ≠ some o ∧ e.traceback ≠ some o))
    borrowed := s.borrowed
    err := some e
    buffers := s.buffers }

/-- The failed-resize effect: the cell and the owned reference are gone. -/
def Invocation.resizeDiscard (s : Invocation) (o : ObjId) : Invocation :=
  { heap := s.heap.eraseId o, owned := List.removeId s.owned o
    borrowed := s.borrowed, err := s.err, buffers := s.buffers }

/-- The first entry key whose denotation equals `k`, if any. -/
def Heap.findKeyEqualB : Heap → List (ObjId × ObjId) → ObjId → Option ObjId
  | _, [], _ => none
  | h, p :: ps, k => if h.keyEqualB p.1 k then some p.1 else Heap.findKeyEqualB h ps k

theorem List.replaceKey_eq_none_not_mem {es : List (ObjId × ObjId)} {k v : ObjId} :
    ∀ {es' : List (ObjId × ObjId)}, List.replaceKey es k v = (es', none) →
      k ∉ es.map Prod.fst := by
  induction es with
  | nil => intro es' h; simp
  | cons q rest ih =>
      intro es' h hk
      obtain ⟨k', v'⟩ := q
      rw [List.map_cons, List.mem_cons] at hk
      simp only [List.replaceKey] at h
      by_cases hq : k' = k
      · rw [if_pos hq] at h
        injection h with _ h2
        exact absurd h2 (by simp)
      · rw [if_neg hq] at h
        cases hrec : List.replaceKey rest k v with
        | mk rest' old' =>
            rw [hrec] at h
            change ((k', v') :: rest', old') = (es', none) at h
            injection h with _ h2
            rcases hk with hk | hk
            · exact hq hk.symm
            · exact ih (by rw [hrec, h2]) hk

theorem Heap.findKeyEqualB_eq_none {h : Heap} {es : List (ObjId × ObjId)} {k : ObjId}
    (hfind : h.findKeyEqualB es k = none) :
    ∀ p, p ∈ es → h.keyEqualB p.1 k = false := by
  induction es with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
      intro p hp
      simp only [Heap.findKeyEqualB] at hfind
      by_cases hq : h.keyEqualB q.1 k = true
      · rw [if_pos hq] at hfind
        exact absurd hfind (by simp)
      · rw [if_neg hq] at hfind
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Bool.eq_false_iff.mpr hq
        · exact ih hfind p hp

theorem PyObject.keyEqualB_comm (a b : PyObject) :
    a.keyEqualB b = b.keyEqualB a := by
  cases a <;> cases b <;> simp [PyObject.keyEqualB, eq_comm]

theorem Heap.keyEqualB_comm (h : Heap) (a b : ObjId) :
    h.keyEqualB a b = h.keyEqualB b a := by
  unfold Heap.keyEqualB
  cases h.lookup a <;> cases h.lookup b <;> simp [PyObject.keyEqualB_comm]

theorem Heap.keysDistinct_append_singleton {h : Heap} {es : List (ObjId × ObjId)}
    {k v : ObjId} (hkeys : h.keysDistinct es = true)
    (hk : ∀ a, a ∈ es.map Prod.fst → h.keyEqualB a k = false) :
    h.keysDistinct (es ++ [(k, v)]) = true := by
  rw [Heap.keysDistinct_eq_fst] at hkeys ⊢
  rw [List.map_append, List.map_singleton]
  rw [List.all_append, Bool.and_eq_true_iff]
  constructor
  · rw [List.all_eq_true]
    intro a ha
    have ha' := List.all_eq_true.mp hkeys a ha
    rw [List.all_append, Bool.and_eq_true_iff]
    constructor
    · rw [List.all_eq_true]
      intro b hb
      exact List.all_eq_true.mp ha' b hb
    · rw [List.all_eq_true]
      intro b hb
      rw [List.mem_singleton] at hb
      subst b
      by_cases hak : a = k
      · simp [hak]
      · have hkb : h.keyEqualB a k = false := hk a ha
        simp [hak, hkb]
  · rw [List.all_eq_true]
    intro b hb
    change b ∈ [k] at hb
    rw [List.mem_singleton] at hb
    subst b
    rw [List.all_eq_true]
    intro b' hb'
    change b' ∈ es.map Prod.fst ++ [k] at hb'
    rw [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with hb' | rfl
    · by_cases hbkeq : k = b'
      · simp [hbkeq]
      · have hkb : h.keyEqualB k b' = false := by
          rw [Heap.keyEqualB_comm]
          exact hk b' hb'
        simp [hbkeq, hkb]
    · simp

theorem dictInsert_facts {S : Singletons} {s : Invocation} {d k v : ObjId}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hsafe : Invocation.Safe S s) (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', none))
    (hfindF : s.heap.findKeyEqualB es k = none) :
    ((es ++ [(k, v)]).map Prod.fst).Nodup ∧
      s.heap.keysDistinct (es ++ [(k, v)]) = true := by
  have hmemc : (d, c) ∈ s.heap := Heap.mem_of_lookup hd
  have hknot : k ∉ es.map Prod.fst := List.replaceKey_eq_none_not_mem hfind
  have hkeynd : (es.map Prod.fst).Nodup := by
    have h := List.all_eq_true.mp hsafe.1.heap.key_nodup (d, c) hmemc
    rw [hc] at h
    exact of_decide_eq_true h
  have hnodup : ((es ++ [(k, v)]).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_singleton]
    refine List.nodup_append.mpr ⟨hkeynd, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact fun hab => hknot (hab ▸ ha)
  have hkeys : s.heap.keysDistinct es = true := by
    have h := List.all_eq_true.mp hsafe.1.heap.keys_distinct (d, c) hmemc
    rw [hc] at h
    exact h
  have hk0 := Heap.findKeyEqualB_eq_none hfindF
  have hk' : ∀ a, a ∈ es.map Prod.fst → s.heap.keyEqualB a k = false := by
    intro a ha
    obtain ⟨p, hp, hp1⟩ := List.mem_map.mp ha
    rw [← hp1]
    exact hk0 p hp
  exact ⟨hnodup, Heap.keysDistinct_append_singleton hkeys hk'⟩

/-- A dict upsert: replace the first entry with key id `k`, or insert. -/
def Invocation.dictUpsert (s : Invocation) (d k v : ObjId) : Invocation :=
  match s.heap.lookup d with
  | some c =>
      match c.obj with
      | .dict es =>
          match s.heap.findKeyEqualB es k with
          | none => s.dictInsert d k v
          | some old => s.dictReplace d old v
      | _ => s
  | none => s

/-- The successful dict-upsert post. -/
def DictSetPost (s : Invocation) (d k v : ObjId) (t : Invocation) : Prop :=
  t = s.dictUpsert d k v

/-- A new reference owned by the callee's caller, outside the modelled heap. -/
def ExternalOwned (s : Invocation) (o : ObjId) (t : Invocation) : Prop :=
  o ∉ s.heap.objects ∧ o ∉ s.owned ∧ o ∉ s.borrowed ∧
    t = { s with owned := o :: s.owned }

/-- The success shape of an interpreter-running call. -/
abbrev RunsPythonOk := ExternalOwned

/-- The failure shape of an interpreter-running call: the slot is set and the
modelled sets are unchanged. -/
def RunsPythonErr (s : Invocation) (e : PyErr) (t : Invocation) : Prop :=
  t = { s with err := some e }

/-- Every reference the raised exception names is live in the pre-state. -/
def RaiseRefsLive (s t : Invocation) : Prop :=
  ∀ e, t = s.raise e → ∀ o, o ∈ e.value.toList ++ e.traceback.toList →
    s.heap.live o = true

/-- The observed count of every error-slot reference has room for the owned
reference the fetch will take. -/
def ErrorRefsCounted (s : Invocation) : Prop :=
  ∀ o, o ∈ s.errRefs → ∀ c, s.heap.lookup o = some c →
    s.referenceCount o + 1 ≤ c.refcnt ∨ c.immortal = true

/-- The parse format the two argument-parsing entry points accept. -/
def argParseTupleFormat : Int := 0

/-! ### Contract table -/

def unicodeNew (E : Env) : Contract where
  shape :=
    { name := "PyUnicode_New", params := [param "size" .scalar, param "maxchar" .scalar], returns := .newRef }
  hyp := E.layout.unicode.Assumptions
  pre := fun _ a => match a with
      | [.num size, .num maxchar] => 0 ≤ size ∧ 0 ≤ maxchar ∧ maxchar ≤ 0x10FFFF
      | _ => False
  postOk := fun s a r out t => match a with
      | [.num size, .num maxchar] =>
        ∃ o cps, cps.length = size.toNat ∧ (∀ c, c ∈ cps → c ≤ maxchar.toNat) ∧
          r = .newRef o ∧ out = [] ∧
          t = s.alloc o (.str ⟨StrKind.ofMaxChar maxchar.toNat, cps⟩)
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.num _, .num _] => e = ⟨.memory, "PyUnicode_New", none, none⟩ ∧ t = s.raise ⟨.memory, "PyUnicode_New", none, none⟩
      | _ => False

def dictNewPresized (E : Env) : Contract where
  shape :=
    { name := "_PyDict_NewPresized", params := [param "minused" .scalar], returns := .newRef, isPrivate := true }
  hyp := E.privateLinked = true
  pre := fun _ a => match a with
      | [.num m] => 0 ≤ m
      | _ => False
  postOk := fun s a r out t => match a with
      | [.num _] => AllocPost s (.dict []) r t ∧ out = []
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.num _] => e = ⟨.memory, "_PyDict_NewPresized", none, none⟩ ∧ t = s.raise ⟨.memory, "_PyDict_NewPresized", none, none⟩
      | _ => False

def dictSetItemKnownHash (E : Env) : Contract where
  shape :=
    { name := "_PyDict_SetItem_KnownHash",
      params := [param "d" .borrowed, param "k" .borrowed, param "v" .borrowed, param "hash" .scalar],
      returns := .scalar, isPrivate := true }
  hyp := E.privateLinked = true
  pre := fun s a => match a with
    | [.obj (some d), .obj (some k), .obj (some v), .num h] =>
        ∃ es, CellIs s d (.dict es) ∧ s.heap.live k = true ∧ s.heap.live v = true ∧
          h = hashScalar (((s.heap.lookup k).map (fun c => c.obj.hashModelB)).getD 0)
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some d), .obj (some k), .obj (some v), .num _] =>
        r = .int 0 ∧ DictSetPost s d k v t
    | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
    | [.obj (some _), .obj (some _), .obj (some _), .num _] =>
        e = ⟨.type, "unhashable", none, none⟩ ∧ t = s.raise ⟨.type, "unhashable", none, none⟩
    | _ => False

def objectHash (E : Env) : Contract where
  shape :=
    { name := "PyObject_Hash", params := [param "o" .borrowed], returns := .scalar }
  hyp := True
  pre := fun s a => match a with
      | [.obj (some o)] => s.heap.live o = true ∧ HashModeled (s.heap.lookup o)
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some o)] =>
        r = .int (hashScalar (((s.heap.lookup o).map (fun c => c.obj.hashModelB)).getD 0)) ∧
          t = s
      | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.type, "unhashable", none, none⟩ ∧ t = s.raise ⟨.type, "unhashable", none, none⟩
      | _ => False

def unicodeFromStringAndSize (E : Env) : Contract where
  shape :=
    { name := "PyUnicode_FromStringAndSize", params := [param "s" .scalar, param "n" .scalar], returns := .newRef }
  hyp := True
  pre := fun _ a => match a with
      | [.num p, .num n] => 0 < p ∧ 0 ≤ n
      | _ => False
  postOk := fun s a r out t => match a with
      | [.num _, .num n] =>
        ∃ o st, r = .newRef o ∧ st.codePoints.length ≤ n.toNat ∧ st.wellFormed ∧
          st.scalarOnly ∧ t = s.alloc o (.str st)
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.num _, .num _] => e = ⟨.value, "decode", none, none⟩ ∧ t = s.raise ⟨.value, "decode", none, none⟩
      | _ => False

def listNew (E : Env) : Contract where
  shape :=
    { name := "PyList_New", params := [param "n" .scalar], returns := .newRef }
  hyp := E.layout.sequence.Assumptions
  pre := fun _ a => match a with
      | [.num n] => 0 ≤ n
      | _ => False
  postOk := fun s a r out t => match a with
      | [.num _] => AllocPost s (.list []) r t ∧ out = []
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.num _] => e = ⟨.memory, "PyList_New", none, none⟩ ∧ t = s.raise ⟨.memory, "PyList_New", none, none⟩
      | _ => False

def dictNew (E : Env) : Contract where
  shape :=
    { name := "PyDict_New", params := [], returns := .newRef }
  hyp := E.layout.dict.Assumptions
  pre := fun _ a => match a with
      | [] => True
      | _ => False
  postOk := fun s a r out t => match a with
      | [] => AllocPost s (.dict []) r t ∧ out = []
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [] => e = ⟨.memory, "PyDict_New", none, none⟩ ∧ t = s.raise ⟨.memory, "PyDict_New", none, none⟩
      | _ => False

def longFromLongLong (E : Env) : Contract where
  shape :=
    { name := "PyLong_FromLongLong", params := [param "v" .scalar], returns := .newRef }
  hyp := E.layout.long.Assumptions
  pre := fun _ a => match a with
      | [.num _] => True
      | _ => False
  postOk := fun s a r out t => match a with
      | [.num v] => AllocPost s (.int (PyLong.ofInt v)) r t ∧ out = []
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.num _] => e = ⟨.memory, "long", none, none⟩ ∧ t = s.raise ⟨.memory, "long", none, none⟩
      | _ => False

def longFromUnsigned (E : Env) : Contract where
  shape :=
    { name := "PyLong_FromUnsignedLongLong", params := [param "v" .scalar], returns := .newRef }
  hyp := E.layout.long.Assumptions
  pre := fun _ a => match a with
      | [.num v] => 0 ≤ v
      | _ => False
  postOk := fun s a r out t => match a with
      | [.num v] => AllocPost s (.int (PyLong.ofNat v.toNat)) r t ∧ out = []
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.num _] => e = ⟨.memory, "long", none, none⟩ ∧ t = s.raise ⟨.memory, "long", none, none⟩
      | _ => False

def longFromString (E : Env) : Contract where
  shape :=
    { name := "PyLong_FromString",
      params := [param "s" .scalar, param "pend" .scalar, param "base" .scalar], returns := .newRef }
  hyp := E.layout.long.Assumptions
  pre := fun _ a => match a with
    | [.num p, .num _, .num b] => 0 < p ∧ b = 10
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .num _, .num _] =>
        ∃ o n, r = .newRef o ∧ n.wellFormed ∧ o ∉ s.heap.objects ∧ o ∉ s.owned ∧ o ∉ s.borrowed ∧ t = s.alloc o (.int n)
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.num _, .num _, .num _] => e = ⟨.value, "digit limit", none, none⟩ ∧ t = s.raise ⟨.value, "digit limit", none, none⟩
    | _ => False

def floatFromDouble (E : Env) : Contract where
  shape :=
    { name := "PyFloat_FromDouble", params := [param "d" .scalar], returns := .newRef }
  hyp := E.layout.float.Assumptions
  pre := fun _ a => match a with
      | [.num v] => 0 ≤ v ∧ v < 2 ^ 64
      | _ => False
  postOk := fun s a r out t => match a with
      | [.num v] => AllocPost s (.float (Float.ofBits (UInt64.ofNat v.toNat))) r t ∧ out = []
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.num _] => e = ⟨.memory, "float", none, none⟩ ∧ t = s.raise ⟨.memory, "float", none, none⟩
      | _ => False

def stringToDouble (E : Env) : Contract where
  shape :=
    { name := "PyOS_string_to_double",
      params := [param "s" .scalar, param "endptr" .scalar,
      { name := "overflow_exception", mode := .borrowed, nullable := true }], returns := .scalar }
  hyp := True
  pre := fun _ a => match a with
    | [.num p, .num _, .obj _] => 0 < p
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .num _, .obj _] => ∃ f, r = .fp f ∧ t = s
    | _ => False
  postErr := fun s a r out e t => match a with
    | [.num _, .num _, .obj ov] =>
        r = .fp 0 ∧ out = [] ∧
        ((ov = none ∧ e = ⟨.value, "invalid", none, none⟩ ∧ t = s.raise ⟨.value, "invalid", none, none⟩) ∨
        (∃ o, ov = some o ∧ e = ⟨.overflow, "overflow", some o, none⟩ ∧ t = s.raise ⟨.overflow, "overflow", some o, none⟩))
    | _ => False

def errOccurred (E : Env) : Contract where
  shape :=
    { name := "PyErr_Occurred", params := [], returns := .borrowed, mayRaise := false }
  hyp := True
  pre := fun _ a => match a with
      | [] => True
      | _ => False
  postOk := fun s a r out t => match a with
      | [] => t = s ∧ ((s.err = none ∧ r = .null) ∨
        (∃ e, s.err = some e ∧ ∃ x, r = .borrow x))
      | _ => False
  postErr := fun _ _ _ _ _ _ => False

def errClear (E : Env) : Contract where
  shape :=
    { name := "PyErr_Clear", params := [], returns := .void, mayRaise := false }
  hyp := True
  pre := fun _ a => match a with
      | [] => True
      | _ => False
  postOk := fun s a r out t => match a with
      | [] => r = .null ∧ t = s.clearErr
      | _ => False
  postErr := fun _ _ _ _ _ _ => False

def incRef (E : Env) : Contract where
  shape :=
    { name := "Py_IncRef", params := [param "o" .borrowed], returns := .void, mayRaise := false }
  hyp := True
  pre := fun s a => match a with
      | [.obj (some o)] => s.heap.live o = true
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some o)] => r = .null ∧ t = s.acquire o
      | _ => False
  postErr := fun _ _ _ _ _ _ => False

def decRef (E : Env) : Contract where
  shape :=
    { name := "Py_DecRef", params := [param "o" .stolen], returns := .void,
      mayRaise := false, runsPython := true }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o)] => o ∈ s.owned ∧ o ∉ s.errRefs
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o)] => r = .null ∧ t = s.release o
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def argParseTuple (E : Env) : Contract where
  shape :=
    { name := "PyArg_ParseTuple",
      params := [param "args" .borrowed, param "format" .scalar], returns := .scalar }
  hyp := True
  pre := fun _ a => match a with
    | [.obj (some _), .num f] => f = argParseTupleFormat
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some tup), .num _] =>
        ∃ b, TupleOfBytes s tup b ∧ r = .int 1 ∧ out = [.obj (some b)] ∧
          t = s.takeBorrow b
    | _ => False
  postErr := fun s a r out e t => r = .int 0 ∧ out = [] ∧ match a with
    | [.obj (some _), .num _] => e = ⟨.type, "arguments", none, none⟩ ∧ t = s.raise ⟨.type, "arguments", none, none⟩
    | _ => False

def bytesAsString (E : Env) : Contract where
  shape :=
    { name := "PyBytes_AsString", params := [param "o" .borrowed], returns := .borrowed }
  hyp := True
  pre := fun s a => match a with
      | [.obj (some o)] => ∃ bt, CellIs s o (.bytes bt)
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some o)] =>
          ∃ bt, CellIs s o (.bytes bt) ∧
            r = .raw (bufferPtrRepr o 0) ∧ out = [] ∧ t = s
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.type, "not bytes", none, none⟩ ∧ t = s.raise ⟨.type, "not bytes", none, none⟩
      | _ => False

theorem bytesAsString_post_exact {E : Env} {s : Invocation}
    {o : ObjId} {r : ApiResult} {out : List Arg} {t : Invocation} :
    (bytesAsString E).postOk s [.obj (some o)] r out t ↔
      ∃ bt, CellIs s o (.bytes bt) ∧
        r = .raw (bufferPtrRepr o 0) ∧ out = [] ∧ t = s := by
  unfold bytesAsString
  rfl

def bytesAsStringAndSize (E : Env) : Contract where
  shape :=
    { name := "PyBytes_AsStringAndSize",
      params := [param "o" .borrowed, param "buf" .scalar, param "len" .scalar],
      returns := .scalar }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o), .num _, .num _] => ∃ bt, CellIs s o (.bytes bt)
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o), .num _, .num _] =>
        ∃ bt, CellIs s o (.bytes bt) ∧ r = .int 0 ∧
          out = [.num (bufferPtrRepr o 0 : Int), .num (bt.size : Int)] ∧ t = s
    | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
    | [.obj (some _), .num _, .num _] => e = ⟨.type, "not bytes", none, none⟩ ∧ t = s.raise ⟨.type, "not bytes", none, none⟩
    | _ => False

theorem bytesAsStringAndSize_post_exact {E : Env} {s : Invocation}
    {o : ObjId} {r : ApiResult} {out : List Arg} {t : Invocation} :
    (bytesAsStringAndSize E).postOk s [.obj (some o), .num 0, .num 0] r out t ↔
      ∃ bt, CellIs s o (.bytes bt) ∧ r = .int 0 ∧
        out = [.num (bufferPtrRepr o 0 : Int), .num (bt.size : Int)] ∧ t = s := by
  unfold bytesAsStringAndSize
  rfl

def bytesSize (E : Env) : Contract where
  shape :=
    { name := "PyBytes_Size", params := [param "o" .borrowed], returns := .scalar }
  hyp := True
  pre := fun s a => match a with
      | [.obj (some o)] => ∃ bt, CellIs s o (.bytes bt)
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some o)] =>
        ∃ bt, CellIs s o (.bytes bt) ∧ r = .int (bt.size : Int) ∧ t = s
      | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.type, "not bytes", none, none⟩ ∧ t = s.raise ⟨.type, "not bytes", none, none⟩
      | _ => False

def byteArrayAsString (E : Env) : Contract where
  shape :=
    { name := "PyByteArray_AsString", params := [param "o" .borrowed], returns := .borrowed }
  hyp := True
  pre := fun s a => match a with
      | [.obj (some o)] => ∃ ba, CellIs s o (.byteArray ba)
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some o)] =>
          ∃ ba, CellIs s o (.byteArray ba) ∧
            r = .raw (bufferPtrRepr o 0) ∧ out = [] ∧ t = s
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.type, "not bytearray", none, none⟩ ∧ t = s.raise ⟨.type, "not bytearray", none, none⟩
      | _ => False

theorem byteArrayAsString_post_exact {E : Env} {s : Invocation}
    {o : ObjId} {r : ApiResult} {out : List Arg} {t : Invocation} :
    (byteArrayAsString E).postOk s [.obj (some o)] r out t ↔
      ∃ ba, CellIs s o (.byteArray ba) ∧
        r = .raw (bufferPtrRepr o 0) ∧ out = [] ∧ t = s := by
  unfold byteArrayAsString
  rfl

def byteArraySize (E : Env) : Contract where
  shape :=
    { name := "PyByteArray_Size", params := [param "o" .borrowed], returns := .scalar }
  hyp := True
  pre := fun s a => match a with
      | [.obj (some o)] => ∃ ba, CellIs s o (.byteArray ba)
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some o)] =>
          ∃ ba, CellIs s o (.byteArray ba) ∧
            r = .int (ba.data.length : Int) ∧ out = [] ∧ t = s
      | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.type, "not bytearray", none, none⟩ ∧ t = s.raise ⟨.type, "not bytearray", none, none⟩
      | _ => False

theorem byteArraySize_post_exact {E : Env} {s : Invocation}
    {o : ObjId} {r : ApiResult} {out : List Arg} {t : Invocation} :
    (byteArraySize E).postOk s [.obj (some o)] r out t ↔
      ∃ ba, CellIs s o (.byteArray ba) ∧
        r = .int (ba.data.length : Int) ∧ out = [] ∧ t = s := by
  unfold byteArraySize
  rfl

def unicodeAsUTF8AndSize (E : Env) : Contract where
  shape :=
    { name := "PyUnicode_AsUTF8AndSize",
      params := [param "o" .borrowed, param "len" .scalar], returns := .borrowed }
  hyp := E.unicodeProbe.Consistent E.layout.unicode
  pre := fun s a => match a with
    | [.obj (some o), .num _] => ∃ st, CellIs s o (.str st) ∧ st.scalarOnly
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o), .num _] =>
        ∃ st, CellIs s o (.str st) ∧ r = .raw (bufferPtrRepr o 0) ∧
          out = [.num (st.utf8Length : Int)] ∧ t = s
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some _), .num _] => e = ⟨.value, "encode", none, none⟩ ∧ t = s.raise ⟨.value, "encode", none, none⟩
    | _ => False

theorem unicodeAsUTF8AndSize_post_exact {E : Env} {s : Invocation}
    {o : ObjId} {r : ApiResult} {out : List Arg} {t : Invocation} :
    (unicodeAsUTF8AndSize E).postOk s [.obj (some o), .num 0] r out t ↔
      ∃ st, CellIs s o (.str st) ∧
        r = .raw (bufferPtrRepr o 0) ∧
        out = [.num (st.utf8Length : Int)] ∧ t = s := by
  unfold unicodeAsUTF8AndSize
  rfl

def objectGetBuffer (E : Env) : Contract where
  shape :=
    { name := "PyObject_GetBuffer",
      params := [param "o" .borrowed, param "view" .scalar, param "flags" .scalar],
      returns := .scalar }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o), .num tokI, .num flagsI] =>
        0 ≤ tokI ∧ s.tokensNodup ∧ s.heap.live o = true ∧ o ∉ s.owned ∧
        flagsI = (PyBUF_CONTIG_RO : Int) ∧
        lookupBufferToken s tokI.toNat = none
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o), .num tokI, .num flagsI] =>
        0 ≤ tokI ∧ flagsI = (PyBUF_CONTIG_RO : Int) ∧
        ∃ d, s.bufferDescriptor? o = some d ∧ d.contiguous = true ∧
          r = .int 0 ∧ out = [.num (d.ptr : Int), .num d.len] ∧
          t = s.acquireBuffer o tokI.toNat flagsI.toNat d
    | _ => False
  postErr := fun s a r out e t => match a with
    | [.obj (some o), .num _, .num flagsI] =>
        flagsI = (PyBUF_CONTIG_RO : Int) ∧ r = .int (-1) ∧ out = [] ∧
        t = s.raise e ∧
        (match s.bufferRefusalClass o with
         | some cls => e.cls = cls
         | none => False)
    | _ => False

theorem objectGetBuffer_post_exact {E : Env} {s : Invocation}
    {o : ObjId} {tok flags : Int} {r : ApiResult} {out : List Arg} {t : Invocation} :
    (objectGetBuffer E).postOk s [.obj (some o), .num tok, .num flags] r out t ↔
      0 ≤ tok ∧ flags = (PyBUF_CONTIG_RO : Int) ∧
      ∃ d, s.bufferDescriptor? o = some d ∧ d.contiguous = true ∧
        r = .int 0 ∧ out = [.num (d.ptr : Int), .num d.len] ∧
        t = s.acquireBuffer o tok.toNat flags.toNat d := by
  unfold objectGetBuffer
  rfl

theorem objectGetBuffer_postErr_exact {E : Env} {s : Invocation}
    {o : ObjId} {tok flags : Int} {r : ApiResult} {out : List Arg}
    {e : PyErr} {t : Invocation} :
    (objectGetBuffer E).postErr s [.obj (some o), .num tok, .num flags] r out e t ↔
      flags = (PyBUF_CONTIG_RO : Int) ∧ r = .int (-1) ∧ out = [] ∧
      t = s.raise e ∧
      (match s.bufferRefusalClass o with
       | some cls => e.cls = cls
       | none => False) := by
  unfold objectGetBuffer
  rfl

def bufferRelease (E : Env) : Contract where
  shape :=
    { name := "PyBuffer_Release", params := [param "view" .scalar], returns := .void,
      mayRaise := false, runsPython := true }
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

theorem bufferRelease_pre_exact {E : Env} {s : Invocation} {tok : Int} :
    (bufferRelease E).pre s [.num tok] ↔
      0 ≤ tok ∧ s.tokensNodup ∧ ∃ b, lookupBufferToken s tok.toNat = some b ∧
        b.viewObj ∈ s.owned ∧ b.viewObj ∉ s.errRefs := by
  unfold bufferRelease
  rfl

theorem bufferRelease_post_exact {E : Env} {s : Invocation}
    {tok : Int} {r : ApiResult} {out : List Arg} {t : Invocation} :
    (bufferRelease E).postOk s [.num tok] r out t ↔
      0 ≤ tok ∧ ∃ b, lookupBufferToken s tok.toNat = some b ∧
        b.viewObj ∈ s.owned ∧ b.viewObj ∉ s.errRefs ∧
        r = .null ∧ out = [] ∧ t = s.releaseBufferToken tok.toNat := by
  unfold bufferRelease
  rfl

def typeIsSubtype (E : Env) : Contract where
  shape :=
    { name := "PyType_IsSubtype",
      params := [param "a" .borrowed, param "b" .borrowed], returns := .scalar, mayRaise := false }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some x), .obj (some y)] => s.heap.live x = true ∧ s.heap.live y = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _), .obj (some _)] =>
        ∃ v, r = .int v ∧ (v = 0 ∨ v = 1) ∧ t = s
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def errExceptionMatches (E : Env) : Contract where
  shape :=
    { name := "PyErr_ExceptionMatches", params := [param "t" .borrowed],
      returns := .scalar, mayRaise := false }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some x)] => s.heap.live x = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _)] => ∃ v, r = .int v ∧ (v = 0 ∨ v = 1) ∧ t = s
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def bytesFromStringAndSize (E : Env) : Contract where
  shape :=
    { name := "PyBytes_FromStringAndSize",
      params := [param "s" .scalar, param "n" .scalar], returns := .newRef }
  hyp := E.layout.bytes.Holds
  pre := fun _ a => match a with
    | [.num p, .num n] => 0 ≤ p ∧ 0 ≤ n
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .num n] => ∃ o bt, bt.size = n.toNat ∧ r = .newRef o ∧
        t = s.alloc o (.bytes bt)
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.num _, .num _] => e = ⟨.memory, "bytes", none, none⟩ ∧ t = s.raise ⟨.memory, "bytes", none, none⟩
    | _ => False

def bytesResize (E : Env) : Contract where
  shape :=
    { name := "_PyBytes_Resize",
      params := [param "pv" .stolen, param "newsize" .scalar], returns := .scalar,
      mayRaise := true, stealsOnError := true, isPrivate := true, isWeak := true }
  hyp := E.layout.bytes.Holds ∧ E.bytesResizeReady = true
  pre := fun s a => match a with
    | [.obj (some o), .num n] =>
        ∃ bt c, CellIs s o (.bytes bt) ∧ s.heap.lookup o = some c ∧ 0 ≤ n ∧
          o ∈ s.owned ∧ o ∉ s.borrowed
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o), .num n] =>
        ∃ bt bt', CellIs s o (.bytes bt) ∧ CellIs t o (.bytes bt') ∧
          bt'.size = n.toNat ∧
          (∀ i, i < Nat.min n.toNat bt.size → bt'[i]? = bt[i]?) ∧
          r = .int 0 ∧ out = [] ∧ t.owned = s.owned ∧ t.borrowed = s.borrowed ∧
          t.err = s.err ∧ t.heap = s.heap.modify o (fun e => { e with obj := .bytes bt' })
    | _ => False
  postErr := fun s a r out e t => match a with
    | [.obj (some o), .num _] =>
        r = .int (-1) ∧ out = [.obj none] ∧ t = (s.resizeDiscard o).raise e
    | _ => False

def listAppend (E : Env) : Contract where
  shape :=
    { name := "PyList_Append",
      params := [param "l" .borrowed, param "item" .borrowed], returns := .scalar }
  hyp := E.layout.sequence.Assumptions
  pre := fun s a => match a with
    | [.obj (some l), .obj (some item)] =>
        ∃ xs, CellIs s l (.list xs) ∧ s.heap.live item = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some l), .obj (some item)] => r = .int 0 ∧ t = s.appendItem l item
    | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
    | [.obj (some _), .obj (some _)] =>
        t = s.raise e ∧ (e.cls = .memory ∨ e.cls = .type)
    | _ => False

def dictSetItem (E : Env) : Contract where
  shape :=
    { name := "PyDict_SetItem",
      params := [param "d" .borrowed, param "k" .borrowed, param "v" .borrowed],
      returns := .scalar }
  hyp := E.layout.dict.Assumptions
  pre := fun s a => match a with
    | [.obj (some d), .obj (some k), .obj (some v)] =>
        ∃ es, CellIs s d (.dict es) ∧ s.heap.live k = true ∧ s.heap.live v = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some d), .obj (some k), .obj (some v)] =>
        r = .int 0 ∧ DictSetPost s d k v t
    | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
    | [.obj (some _), .obj (some _), .obj (some _)] =>
        e = ⟨.type, "unhashable", none, none⟩ ∧ t = s.raise ⟨.type, "unhashable", none, none⟩
    | _ => False

def unicodeDecodeUTF8 (E : Env) : Contract where
  shape :=
    { name := "PyUnicode_DecodeUTF8",
      params := [param "s" .scalar, param "n" .scalar, param "errors" .scalar],
      returns := .newRef }
  hyp := True
  pre := fun _ a => match a with
    | [.num p, .num n, .num _] => 0 < p ∧ 0 ≤ n
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .num n, .num _] =>
        ∃ o st, r = .newRef o ∧ st.codePoints.length ≤ n.toNat ∧ st.wellFormed ∧
          st.scalarOnly ∧ t = s.alloc o (.str st)
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.num _, .num _, .num _] => e = ⟨.value, "decode", none, none⟩ ∧ t = s.raise ⟨.value, "decode", none, none⟩
    | _ => False

def errNewException (E : Env) : Contract where
  shape :=
    { name := "PyErr_NewException",
      params := [param "name" .scalar, { name := "base", mode := .borrowed, nullable := true },
      { name := "dict", mode := .borrowed, nullable := true }], returns := .newRef }
  hyp := True
  pre := fun _ a => match a with
    | [.num nm, .obj _, .obj _] => 0 < nm
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .obj _, .obj _] => AllocPost s (.other "exception") r t ∧ out = []
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.num _, .obj _, .obj _] => e = ⟨.memory, "exception", none, none⟩ ∧ t = s.raise ⟨.memory, "exception", none, none⟩
    | _ => False

def errSetString (E : Env) : Contract where
  shape :=
    { name := "PyErr_SetString",
      params := [param "t" .borrowed, param "msg" .scalar], returns := .void }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some tv), .num _] => s.heap.live tv = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some tv), .num _] =>
        ∃ c, r = .null ∧ out = [] ∧ t = s.raise ⟨c, "PyErr_SetString", some tv, none⟩
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def errNoMemory (E : Env) : Contract where
  shape :=
    { name := "PyErr_NoMemory", params := [], returns := .newRef }
  hyp := True
  pre := fun _ a => match a with
      | [] => True
      | _ => False
  postOk := fun _ _ _ _ _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [] => e = ⟨.memory, "No memory", none, none⟩ ∧ t = s.raise ⟨.memory, "No memory", none, none⟩
      | _ => False

def errFormat (E : Env) : Contract where
  shape :=
    { name := "PyErr_Format",
      params := [param "t" .borrowed, param "format" .scalar], returns := .newRef }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some tv), .num _] => s.heap.live tv = true
    | _ => False
  postOk := fun _ _ _ _ _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some tv), .num _] => ∃ c, e = ⟨c, "PyErr_Format", some tv, none⟩ ∧ t = s.raise ⟨c, "PyErr_Format", some tv, none⟩
    | _ => False

def tupleSize (E : Env) : Contract where
  shape :=
    { name := "PyTuple_Size", params := [param "o" .borrowed], returns := .scalar }
  hyp := E.layout.sequence.Assumptions
  pre := fun s a => match a with
      | [.obj (some o)] => ∃ xs, CellIs s o (.tuple xs)
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some o)] => ∃ xs, CellIs s o (.tuple xs) ∧ r = .int (xs.length : Int) ∧ t = s
      | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.type, "not tuple", none, none⟩ ∧ t = s.raise ⟨.type, "not tuple", none, none⟩
      | _ => False

def tupleGetItem (E : Env) : Contract where
  shape :=
    { name := "PyTuple_GetItem",
      params := [param "o" .borrowed, param "i" .scalar], returns := .borrowed }
  hyp := E.layout.sequence.Assumptions
  pre := fun s a => match a with
    | [.obj (some o), .num i] =>
        ∃ xs, CellIs s o (.tuple xs) ∧ 0 ≤ i ∧ i.toNat < xs.length ∧
          (∀ x, xs[i.toNat]? = some x → x ∉ s.borrowed)
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o), .num i] =>
        ∃ xs x, CellIs s o (.tuple xs) ∧ xs[i.toNat]? = some x ∧
          r = .borrow x ∧ t = s.takeBorrow x
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some o), .num _] =>
        ∃ xs, CellIs s o (.tuple xs) ∧ e = ⟨.value, "index", none, none⟩ ∧ t = s.raise ⟨.value, "index", none, none⟩
    | _ => False

def objectStr (E : Env) : Contract where
  shape :=
    { name := "PyObject_Str", params := [param "o" .borrowed], returns := .newRef,
      runsPython := true }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o)] => s.heap.live o = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _)] => ∃ o', r = .newRef o' ∧ ExternalOwned s o' t
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some _)] => RunsPythonErr s e t
    | _ => False

def longAsLongLongAndOverflow (E : Env) : Contract where
  shape :=
    { name := "PyLong_AsLongLongAndOverflow",
      params := [param "o" .borrowed, param "overflow" .scalar], returns := .scalar }
  hyp := E.layout.long.Assumptions
  pre := fun s a => match a with
    | [.obj (some o), .num _] => ∃ n, CellIs s o (.int n)
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some o), .num _] =>
        ∃ n, CellIs s o (.int n) ∧
          ((r = .int n.toInt ∧ out = [.num 0] ∧ t = s ∧
              -(2 ^ 62) ≤ n.toInt ∧ n.toInt < 2 ^ 62) ∨
            (r = .int (-1) ∧ out = [.num 1] ∧ t = s))
    | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [.num 0] ∧ match a with
    | [.obj (some _), .num _] => e = ⟨.type, "not int", none, none⟩ ∧ t = s.raise ⟨.type, "not int", none, none⟩
    | _ => False

def dictNext (E : Env) : Contract where
  shape :=
    { name := "PyDict_Next",
      params := [param "d" .borrowed, param "pos" .scalar, param "key" .scalar,
      param "value" .scalar], returns := .scalar }
  hyp := E.layout.dict.Assumptions
  pre := fun s a => match a with
    | [.obj (some d), .num p, .num _, .num _] =>
        ∃ es, CellIs s d (.dict es) ∧ 0 ≤ p
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some d), .num p, .num _, .num _] =>
        ∃ es, CellIs s d (.dict es) ∧
          ((∃ i k v, i = p.toNat ∧ es[i]? = some (k, v) ∧ r = .int 1 ∧
              out = [.num (i + 1 : Int), .obj (some k), .obj (some v)] ∧
              t = (s.takeBorrow k).takeBorrow v) ∨
            (es.length ≤ p.toNat ∧ r = .int 0 ∧ out = [.num p, .obj none, .obj none] ∧ t = s))
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def dictCopy (E : Env) : Contract where
  shape :=
    { name := "PyDict_Copy", params := [param "d" .borrowed], returns := .newRef }
  hyp := E.layout.dict.Assumptions
  pre := fun s a => match a with
      | [.obj (some d)] => ∃ es, CellIs s d (.dict es)
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some d)] =>
        ∃ o es, CellIs s d (.dict es) ∧ r = .newRef o ∧ o ∉ s.heap.objects ∧
          o ∉ s.owned ∧ o ∉ s.borrowed ∧
          t = s.allocWithChildren o (.dict es) (es.flatMap (fun e => [e.1, e.2]))
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.memory, "dict copy", none, none⟩ ∧ t = s.raise ⟨.memory, "dict copy", none, none⟩
      | _ => False

def moduleCreate2 (E : Env) : Contract where
  shape :=
    { name := "PyModule_Create2",
      params := [param "def" .scalar, param "apiver" .scalar], returns := .newRef }
  hyp := True
  pre := fun _ a => match a with
    | [.num dp, .num _] => 0 < dp
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .num _] => AllocPost s (.other "module") r t ∧ out = []
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.num _, .num _] => e = ⟨.memory, "module", none, none⟩ ∧ t = s.raise ⟨.memory, "module", none, none⟩
    | _ => False

def moduleAddObjectRef (E : Env) : Contract where
  shape :=
    { name := "PyModule_AddObjectRef",
      params := [param "m" .borrowed, param "name" .scalar, param "o" .borrowed],
      returns := .scalar }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some m), .num _, .obj (some o)] => s.heap.live m = true ∧ s.heap.live o = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _), .num _, .obj (some _)] => r = .int 0 ∧ t = s
    | _ => False
  postErr := fun s a r out e t => r = .int (-1) ∧ out = [] ∧ match a with
    | [.obj (some _), .num _, .obj (some _)] =>
        t = s.raise e ∧ (e.cls = .type ∨ e.cls = .memory)
    | _ => False

def callableCheck (E : Env) : Contract where
  shape :=
    { name := "PyCallable_Check", params := [param "o" .borrowed], returns := .scalar,
      mayRaise := false }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o)] => s.heap.live o = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _)] => ∃ v, r = .int v ∧ (v = 0 ∨ v = 1) ∧ t = s
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def capsuleImport (E : Env) : Contract where
  shape :=
    { name := "PyCapsule_Import",
      params := [param "name" .scalar, param "no_block" .scalar], returns := .borrowed }
  hyp := True
  pre := fun _ a => match a with
    | [.num nm, .num _] => 0 < nm
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .num _] => ∃ p, r = .raw p ∧ t = s
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.num _, .num _] => t = s.raise e ∧ (e.cls = .value ∨ e.cls = .attribute)
    | _ => False

def importImportModule (E : Env) : Contract where
  shape :=
    { name := "PyImport_ImportModule", params := [param "name" .scalar],
      returns := .newRef, runsPython := true }
  hyp := True
  pre := fun _ a => match a with
    | [.num nm] => 0 < nm
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _] => ∃ o, r = .newRef o ∧ ExternalOwned s o t
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.num _] => RunsPythonErr s e t
    | _ => False

def typeGetDict (E : Env) : Contract where
  shape :=
    { name := "PyType_GetDict", params := [param "t" .borrowed], returns := .newRef }
  hyp := True
  pre := fun s a => match a with
      | [.obj (some ty)] => s.heap.live ty = true
      | _ => False
  postOk := fun s a r out t => match a with
      | [.obj (some _)] => ∃ o, r = .newRef o ∧ ExternalOwned s o t
      | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
      | [.obj (some _)] => e = ⟨.type, "not type", none, none⟩ ∧ t = s.raise ⟨.type, "not type", none, none⟩
      | _ => False

def dictGetItemString (E : Env) : Contract where
  shape :=
    { name := "PyDict_GetItemString",
      params := [param "d" .borrowed, param "key" .scalar], returns := .borrowed,
      mayRaise := false }
  hyp := E.layout.dict.Assumptions
  pre := fun s a => match a with
    | [.obj (some d), .num _] => ∃ es, CellIs s d (.dict es)
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some d), .num _] =>
        ((∃ es k v x, CellIs s d (.dict es) ∧ (k, v) ∈ es ∧
            s.heap.lookup v = some x ∧ r = .borrow v ∧ t = s.takeBorrow v) ∨
          (r = .null ∧ t = s)) ∧ t.err = s.err
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def objectGetAttr (E : Env) : Contract where
  shape :=
    { name := "PyObject_GetAttr",
      params := [param "o" .borrowed, param "name" .borrowed], returns := .newRef,
      runsPython := true }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o), .obj (some n)] =>
        s.heap.live o = true ∧ s.heap.live n = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _), .obj (some _)] => ∃ o', r = .newRef o' ∧ ExternalOwned s o' t
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some _), .obj (some _)] =>
        RunsPythonErr s e t ∧ e.cls = .attribute
    | _ => False

def objectGetAttrString (E : Env) : Contract where
  shape :=
    { name := "PyObject_GetAttrString",
      params := [param "o" .borrowed, param "name" .scalar], returns := .newRef,
      runsPython := true }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o), .num _] => s.heap.live o = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _), .num _] => ∃ o', r = .newRef o' ∧ ExternalOwned s o' t
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some _), .num _] =>
        RunsPythonErr s e t ∧ e.cls = .attribute
    | _ => False

def objectCallMethod (E : Env) : Contract where
  shape :=
    { name := "PyObject_CallMethod",
      params := [param "o" .borrowed, param "name" .scalar, param "format" .scalar],
      returns := .newRef, runsPython := true }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some o), .num _, .num _] => s.heap.live o = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _), .num _, .num _] => ∃ o', r = .newRef o' ∧ ExternalOwned s o' t
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some _), .num _, .num _] =>
        RunsPythonErr s e t ∧ (e.cls = .attribute ∨ e.cls = .type)
    | _ => False

def objectVectorcall (E : Env) : Contract where
  shape :=
    { name := "PyObject_Vectorcall",
      params := [param "callable" .borrowed, param "args" .scalar, param "nargsf" .scalar,
      { name := "kwnames", mode := .borrowed, nullable := true }],
      returns := .newRef, runsPython := true }
  hyp := True
  pre := fun s a => match a with
    | [.obj (some f), .num _, .num _, .obj _] => s.heap.live f = true
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some _), .num _, .num _, .obj _] =>
        ∃ o, r = .newRef o ∧ ExternalOwned s o t
    | _ => False
  postErr := fun s a r out e t => r = .null ∧ out = [] ∧ match a with
    | [.obj (some _), .num _, .num _, .obj _] =>
        RunsPythonErr s e t ∧ (e.cls = .type ∨ e.cls = .value)
    | _ => False

def argParseTupleAndKeywords (E : Env) : Contract where
  shape :=
    { name := "PyArg_ParseTupleAndKeywords",
      params := [param "args" .borrowed, { name := "kwargs", mode := .borrowed, nullable := true },
      param "format" .scalar, param "kwlist" .scalar], returns := .scalar }
  hyp := True
  pre := fun _ a => match a with
    | [.obj (some _), .obj _, .num f, .num _] => f = argParseTupleFormat
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj (some tup), .obj _, .num _, .num _] =>
        ∃ b, TupleOfBytes s tup b ∧ r = .int 1 ∧ out = [.obj (some b)] ∧
          t = s.takeBorrow b
    | _ => False
  postErr := fun s a r out e t => r = .int 0 ∧ out = [] ∧ match a with
    | [.obj (some _), .obj _, .num _, .num _] =>
        e = ⟨.type, "arguments", none, none⟩ ∧ t = s.raise ⟨.type, "arguments", none, none⟩
    | _ => False

def errFetch (E : Env) : Contract where
  shape :=
    { name := "PyErr_Fetch",
      params := [param "p_type" .scalar, param "p_value" .scalar, param "p_traceback" .scalar],
      returns := .void, mayRaise := false }
  hyp := True
  pre := fun _ a => match a with
    | [.num _, .num _, .num _] => True
    | _ => False
  postOk := fun s a r out t => match a with
    | [.num _, .num _, .num _] =>
        (∃ e, s.err = some e ∧ t = s.fetch ∧
            out = [.obj none, .obj e.value, .obj e.traceback]) ∨
          (s.err = none ∧ t = s ∧ out = [.obj none, .obj none, .obj none])
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

def errRestore (E : Env) : Contract where
  shape :=
    { name := "PyErr_Restore",
      params := [{ name := "type", mode := .stolen, nullable := true },
      { name := "value", mode := .stolen, nullable := true },
      { name := "traceback", mode := .stolen, nullable := true }],
      returns := .void, mayRaise := false }
  hyp := True
  pre := fun s a => match a with
    | [.obj ty, .obj va, .obj tb] =>
        (∀ o, ty = some o → o ∈ s.owned) ∧
        (∀ o, va = some o → o ∈ s.owned) ∧
        (∀ o, tb = some o → o ∈ s.owned)
    | _ => False
  postOk := fun s a r out t => match a with
    | [.obj ty, .obj va, .obj tb] =>
        ∃ c m, t = s.restoreFetched ty ⟨c, m, va, tb⟩
    | _ => False
  postErr := fun _ _ _ _ _ _ => False

/-- The semantic table, in census order. -/
def contracts (E : Env) : List Contract :=
  [ unicodeNew E, dictNewPresized E, dictSetItemKnownHash E, objectHash E,
    unicodeFromStringAndSize E, listNew E, dictNew E, longFromLongLong E,
    longFromUnsigned E, longFromString E, floatFromDouble E, stringToDouble E,
    errOccurred E, errClear E, incRef E, decRef E, argParseTuple E, bytesAsString E,
    bytesAsStringAndSize E, bytesSize E, byteArrayAsString E, byteArraySize E,
    unicodeAsUTF8AndSize E, objectGetBuffer E, bufferRelease E, typeIsSubtype E,
    errExceptionMatches E, bytesFromStringAndSize E, bytesResize E, listAppend E,
    dictSetItem E, unicodeDecodeUTF8 E, errNewException E, errSetString E,
    errNoMemory E, errFormat E, tupleSize E, tupleGetItem E, objectStr E,
    longAsLongLongAndOverflow E, dictNext E, dictCopy E, moduleCreate2 E,
    moduleAddObjectRef E, callableCheck E, capsuleImport E, importImportModule E,
    typeGetDict E, dictGetItemString E, objectGetAttr E, objectGetAttrString E,
    objectCallMethod E, objectVectorcall E, argParseTupleAndKeywords E, errFetch E,
    errRestore E ]

/-- The table's symbol names, in census order, independent of the environment. -/
def contractNameList : List String :=
  [ "PyUnicode_New", "_PyDict_NewPresized", "_PyDict_SetItem_KnownHash",
    "PyObject_Hash", "PyUnicode_FromStringAndSize", "PyList_New", "PyDict_New",
    "PyLong_FromLongLong", "PyLong_FromUnsignedLongLong", "PyLong_FromString",
    "PyFloat_FromDouble", "PyOS_string_to_double", "PyErr_Occurred", "PyErr_Clear",
    "Py_IncRef", "Py_DecRef",
    "PyArg_ParseTuple", "PyBytes_AsString", "PyBytes_AsStringAndSize", "PyBytes_Size",
    "PyByteArray_AsString", "PyByteArray_Size", "PyUnicode_AsUTF8AndSize",
    "PyObject_GetBuffer", "PyBuffer_Release", "PyType_IsSubtype",
    "PyErr_ExceptionMatches", "PyBytes_FromStringAndSize", "_PyBytes_Resize",
    "PyList_Append", "PyDict_SetItem", "PyUnicode_DecodeUTF8", "PyErr_NewException",
    "PyErr_SetString", "PyErr_NoMemory", "PyErr_Format", "PyTuple_Size",
    "PyTuple_GetItem", "PyObject_Str", "PyLong_AsLongLongAndOverflow", "PyDict_Next",
    "PyDict_Copy", "PyModule_Create2", "PyModule_AddObjectRef", "PyCallable_Check",
    "PyCapsule_Import", "PyImport_ImportModule", "PyType_GetDict",
    "PyDict_GetItemString", "PyObject_GetAttr", "PyObject_GetAttrString",
    "PyObject_CallMethod", "PyObject_Vectorcall",
    "PyArg_ParseTupleAndKeywords", "PyErr_Fetch", "PyErr_Restore" ]

def contractShapeList : List ApiShape :=
  [
    { name := "PyUnicode_New", params := [param "size" .scalar, param "maxchar" .scalar], returns := .newRef },
    { name := "_PyDict_NewPresized", params := [param "minused" .scalar], returns := .newRef, isPrivate := true },
    { name := "_PyDict_SetItem_KnownHash", params := [param "d" .borrowed, param "k" .borrowed, param "v" .borrowed, param "hash" .scalar], returns := .scalar, isPrivate := true },
    { name := "PyObject_Hash", params := [param "o" .borrowed], returns := .scalar },
    { name := "PyUnicode_FromStringAndSize", params := [param "s" .scalar, param "n" .scalar], returns := .newRef },
    { name := "PyList_New", params := [param "n" .scalar], returns := .newRef },
    { name := "PyDict_New", params := [], returns := .newRef },
    { name := "PyLong_FromLongLong", params := [param "v" .scalar], returns := .newRef },
    { name := "PyLong_FromUnsignedLongLong", params := [param "v" .scalar], returns := .newRef },
    { name := "PyLong_FromString", params := [param "s" .scalar, param "pend" .scalar, param "base" .scalar], returns := .newRef },
    { name := "PyFloat_FromDouble", params := [param "d" .scalar], returns := .newRef },
    { name := "PyOS_string_to_double", params := [param "s" .scalar, param "endptr" .scalar, { name := "overflow_exception", mode := .borrowed, nullable := true }], returns := .scalar },
    { name := "PyErr_Occurred", params := [], returns := .borrowed, mayRaise := false },
    { name := "PyErr_Clear", params := [], returns := .void, mayRaise := false },
    { name := "Py_IncRef", params := [param "o" .borrowed], returns := .void, mayRaise := false },
    { name := "Py_DecRef", params := [param "o" .stolen], returns := .void, mayRaise := false, runsPython := true },
    { name := "PyArg_ParseTuple", params := [param "args" .borrowed, param "format" .scalar], returns := .scalar },
    { name := "PyBytes_AsString", params := [param "o" .borrowed], returns := .borrowed },
    { name := "PyBytes_AsStringAndSize", params := [param "o" .borrowed, param "buf" .scalar, param "len" .scalar], returns := .scalar },
    { name := "PyBytes_Size", params := [param "o" .borrowed], returns := .scalar },
    { name := "PyByteArray_AsString", params := [param "o" .borrowed], returns := .borrowed },
    { name := "PyByteArray_Size", params := [param "o" .borrowed], returns := .scalar },
    { name := "PyUnicode_AsUTF8AndSize", params := [param "o" .borrowed, param "len" .scalar], returns := .borrowed },
    { name := "PyObject_GetBuffer", params := [param "o" .borrowed, param "view" .scalar, param "flags" .scalar], returns := .scalar },
    { name := "PyBuffer_Release", params := [param "view" .scalar], returns := .void, mayRaise := false, runsPython := true },
    { name := "PyType_IsSubtype", params := [param "a" .borrowed, param "b" .borrowed], returns := .scalar, mayRaise := false },
    { name := "PyErr_ExceptionMatches", params := [param "t" .borrowed], returns := .scalar, mayRaise := false },
    { name := "PyBytes_FromStringAndSize", params := [param "s" .scalar, param "n" .scalar], returns := .newRef },
    { name := "_PyBytes_Resize", params := [param "pv" .stolen, param "newsize" .scalar], returns := .scalar, mayRaise := true, stealsOnError := true, isPrivate := true, isWeak := true },
    { name := "PyList_Append", params := [param "l" .borrowed, param "item" .borrowed], returns := .scalar },
    { name := "PyDict_SetItem", params := [param "d" .borrowed, param "k" .borrowed, param "v" .borrowed], returns := .scalar },
    { name := "PyUnicode_DecodeUTF8", params := [param "s" .scalar, param "n" .scalar, param "errors" .scalar], returns := .newRef },
    { name := "PyErr_NewException", params := [param "name" .scalar, { name := "base", mode := .borrowed, nullable := true }, { name := "dict", mode := .borrowed, nullable := true }], returns := .newRef },
    { name := "PyErr_SetString", params := [param "t" .borrowed, param "msg" .scalar], returns := .void },
    { name := "PyErr_NoMemory", params := [], returns := .newRef },
    { name := "PyErr_Format", params := [param "t" .borrowed, param "format" .scalar], returns := .newRef },
    { name := "PyTuple_Size", params := [param "o" .borrowed], returns := .scalar },
    { name := "PyTuple_GetItem", params := [param "o" .borrowed, param "i" .scalar], returns := .borrowed },
    { name := "PyObject_Str", params := [param "o" .borrowed], returns := .newRef, runsPython := true },
    { name := "PyLong_AsLongLongAndOverflow", params := [param "o" .borrowed, param "overflow" .scalar], returns := .scalar },
    { name := "PyDict_Next", params := [param "d" .borrowed, param "pos" .scalar, param "key" .scalar, param "value" .scalar], returns := .scalar },
    { name := "PyDict_Copy", params := [param "d" .borrowed], returns := .newRef },
    { name := "PyModule_Create2", params := [param "def" .scalar, param "apiver" .scalar], returns := .newRef },
    { name := "PyModule_AddObjectRef", params := [param "m" .borrowed, param "name" .scalar, param "o" .borrowed], returns := .scalar },
    { name := "PyCallable_Check", params := [param "o" .borrowed], returns := .scalar, mayRaise := false },
    { name := "PyCapsule_Import", params := [param "name" .scalar, param "no_block" .scalar], returns := .borrowed },
    { name := "PyImport_ImportModule", params := [param "name" .scalar], returns := .newRef, runsPython := true },
    { name := "PyType_GetDict", params := [param "t" .borrowed], returns := .newRef },
    { name := "PyDict_GetItemString", params := [param "d" .borrowed, param "key" .scalar], returns := .borrowed, mayRaise := false },
    { name := "PyObject_GetAttr", params := [param "o" .borrowed, param "name" .borrowed], returns := .newRef, runsPython := true },
    { name := "PyObject_GetAttrString", params := [param "o" .borrowed, param "name" .scalar], returns := .newRef, runsPython := true },
    { name := "PyObject_CallMethod", params := [param "o" .borrowed, param "name" .scalar, param "format" .scalar], returns := .newRef, runsPython := true },
    { name := "PyObject_Vectorcall", params := [param "callable" .borrowed, param "args" .scalar, param "nargsf" .scalar, { name := "kwnames", mode := .borrowed, nullable := true }], returns := .newRef, runsPython := true },
    { name := "PyArg_ParseTupleAndKeywords", params := [param "args" .borrowed, { name := "kwargs", mode := .borrowed, nullable := true }, param "format" .scalar, param "kwlist" .scalar], returns := .scalar },
    { name := "PyErr_Fetch", params := [param "p_type" .scalar, param "p_value" .scalar, param "p_traceback" .scalar], returns := .void, mayRaise := false },
    { name := "PyErr_Restore", params := [{ name := "type", mode := .stolen, nullable := true }, { name := "value", mode := .stolen, nullable := true }, { name := "traceback", mode := .stolen, nullable := true }], returns := .void, mayRaise := false } ]

def contractNames (_E : Env) : List String := contractNameList

theorem contracts_map_names (E : Env) :
    (contracts E).map (fun c => c.shape.name) = contractNames E := rfl

theorem contracts_map_shapes (E : Env) :
    (contracts E).map (fun c => c.shape) = contractShapeList := rfl

theorem contractNames_eq_usedSymbols (E : Env) : contractNames E = usedSymbols := rfl

theorem contracts_length (E : Env) : (contracts E).length = 56 := rfl

theorem contracts_cover_surface (E : Env) :
    usedSurface.all (fun a => (contractNames E).contains a.name) = true := by
  rw [show contractNames E = contractNameList from rfl]
  decide

theorem contracts_surface_shapes (E : Env) :
    usedSurface.all (fun a => (contracts E).any (fun c => decide (c.shape = a))) = true := by
  have h : ∀ a, (contracts E).any (fun c => decide (c.shape = a)) =
      contractShapeList.any (fun sh => decide (sh = a)) := by
    intro a
    rw [← contracts_map_shapes (E := E), List.any_map]
    rfl
  simp only [h]
  decide

theorem contracts_shapes_wellFormed (E : Env) :
    (contracts E).all (fun c => decide c.shape.WellFormed) = true := by
  have h : (contracts E).all (fun c => decide c.shape.WellFormed) =
      contractShapeList.all (fun sh => decide sh.WellFormed) := by
    rw [← contracts_map_shapes (E := E), List.all_map]
    rfl
  rw [h]
  decide

theorem unicodeNew_hyp (E : Env) :
    (unicodeNew E).hyp ↔ E.layout.unicode.Assumptions := Iff.rfl

theorem bytesResize_hyp (E : Env) :
    (bytesResize E).hyp ↔ (E.layout.bytes.Holds ∧ E.bytesResizeReady = true) := Iff.rfl

theorem dictPresized_hyp (E : Env) :
    (dictNewPresized E).hyp ↔ E.privateLinked = true := Iff.rfl

theorem knownHash_hyp (E : Env) :
    (dictSetItemKnownHash E).hyp ↔ E.privateLinked = true := Iff.rfl

theorem asUTF8_hyp (E : Env) :
    (unicodeAsUTF8AndSize E).hyp ↔ E.unicodeProbe.Consistent E.layout.unicode := Iff.rfl

/-! ### Contract-level consequences -/

theorem incRef_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {o : ObjId}
    (hsafe : Invocation.Safe S s) (hown : o ∉ s.owned)
    (hpre : (incRef E).pre s [.obj (some o)])
    (hpost : (incRef E).postOk s [.obj (some o)] r out t) : Invocation.Safe S t := by
  dsimp [incRef] at hpre hpost
  obtain ⟨-, ht⟩ := hpost
  subst ht
  exact acquire_wellFormed hsafe hpre hown

theorem decRef_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {o : ObjId}
    (hsafe : Invocation.Safe S s)
    (hpre : (decRef E).pre s [.obj (some o)])
    (hpost : (decRef E).postOk s [.obj (some o)] r out t) : Invocation.Safe S t := by
  dsimp [decRef] at hpre hpost
  obtain ⟨hown, herr⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  subst ht
  exact release_wellFormed hsafe hown herr

theorem listAppend_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {l item : ObjId}
    (hsafe : Invocation.Safe S s)
    (hpre : (listAppend E).pre s [.obj (some l), .obj (some item)])
    (hpost : (listAppend E).postOk s [.obj (some l), .obj (some item)] r out t) :
    Invocation.Safe S t := by
  dsimp [listAppend] at hpre hpost
  obtain ⟨xs, hcell, hitem⟩ := hpre
  obtain ⟨c, hl, hc⟩ := hcell
  obtain ⟨-, ht⟩ := hpost
  subst ht
  exact appendItem_wellFormed hsafe hl hc hitem

theorem dictSetItem_insert_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {d k v : ObjId}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hsafe : Invocation.Safe S s) (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', none))
    (hpre : (dictSetItem E).pre s [.obj (some d), .obj (some k), .obj (some v)])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpost : (dictSetItem E).postOk s [.obj (some d), .obj (some k), .obj (some v)]
      r out t) : Invocation.Safe S t := by
  obtain ⟨hnodup, hdistinct⟩ := dictInsert_facts hsafe hd hc hfind hfresh
  dsimp [dictSetItem] at hpre hpost
  obtain ⟨-, -, hk, hv⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k v = s.dictInsert d k v := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfresh]
  rw [hups] at ht
  subst ht
  exact dictInsert_wellFormed hsafe hd hc hk hv hnodup hdistinct

theorem dictSetItem_replace_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {d k v old : ObjId}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hsafe : Invocation.Safe S s) (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', some old))
    (hfindF : s.heap.findKeyEqualB es k = some k)
    (hpre : (dictSetItem E).pre s [.obj (some d), .obj (some k), .obj (some v)])
    (hnotSelf : old ≠ d) (hbor : old ∉ s.borrowed) (herr : old ∉ s.errRefs)
    (hpost : (dictSetItem E).postOk s [.obj (some d), .obj (some k), .obj (some v)]
      r out t) : Invocation.Safe S t := by
  dsimp [dictSetItem] at hpre hpost
  obtain ⟨-, -, -, hv⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k v = s.dictReplace d k v := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfindF]
  rw [hups] at ht
  subst ht
  exact dictReplace_wellFormed hsafe hd hc hfind hv hnotSelf hbor herr

theorem dictSetItem_replace_denot_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {d k v old oldVal : ObjId}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hsafe : Invocation.Safe S s) (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfindF : s.heap.findKeyEqualB es k = some old)
    (hfind : List.replaceKey es old v = (es', some oldVal))
    (hnotSelf : oldVal ≠ d) (hbor : oldVal ∉ s.borrowed) (herr : oldVal ∉ s.errRefs)
    (hpre : (dictSetItem E).pre s [.obj (some d), .obj (some k), .obj (some v)])
    (hpost : (dictSetItem E).postOk s [.obj (some d), .obj (some k), .obj (some v)] r out t) :
    Invocation.Safe S t := by
  dsimp [dictSetItem] at hpre hpost
  obtain ⟨-, -, -, hv⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k v = s.dictReplace d old v := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfindF]
  rw [hups] at ht
  subst ht
  exact dictReplace_wellFormed hsafe hd hc hfind hv hnotSelf hbor herr

theorem knownHashSetItem_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {d k v : ObjId} {h : Int}
    {es es' : List (ObjId × ObjId)} {c : HeapObject}
    (hsafe : Invocation.Safe S s) (hd : s.heap.lookup d = some c) (hc : c.obj = .dict es)
    (hfind : List.replaceKey es k v = (es', none))
    (hpre : (dictSetItemKnownHash E).pre s
      [.obj (some d), .obj (some k), .obj (some v), .num h])
    (hfresh : s.heap.findKeyEqualB es k = none)
    (hpost : (dictSetItemKnownHash E).postOk s
      [.obj (some d), .obj (some k), .obj (some v), .num h] r out t) :
    Invocation.Safe S t := by
  obtain ⟨hnodup, hdistinct⟩ := dictInsert_facts hsafe hd hc hfind hfresh
  dsimp [dictSetItemKnownHash] at hpre hpost
  obtain ⟨-, -, hk, hv, -⟩ := hpre
  obtain ⟨-, ht⟩ := hpost
  unfold DictSetPost at ht
  have hups : s.dictUpsert d k v = s.dictInsert d k v := by
    unfold Invocation.dictUpsert
    rw [hd]
    simp [hc, hfresh]
  rw [hups] at ht
  subst ht
  exact dictInsert_wellFormed hsafe hd hc hk hv hnodup hdistinct

theorem setString_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {tv : ObjId} {m : Int}
    (hsafe : Invocation.Safe S s) (hlive : RaiseRefsLive s t)
    (hpost : (errSetString E).postOk s [.obj (some tv), .num m] r out t) :
    Invocation.Safe S t := by
  dsimp [errSetString] at hpost
  obtain ⟨c, -, -, ht⟩ := hpost
  subst ht
  refine raise_wellFormed hsafe ?_
  intro o ho
  exact hlive ⟨c, "PyErr_SetString", _, none⟩ rfl o ho

theorem clearErr_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hpost : (errClear E).postOk s [] r out t) : Invocation.Safe S t := by
  dsimp [errClear] at hpost
  obtain ⟨-, ht⟩ := hpost
  subst ht
  exact clearErr_wellFormed hsafe

theorem noMemory_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg} {e : PyErr}
    (hsafe : Invocation.Safe S s)
    (hpost : (errNoMemory E).postErr s [] r out e t) : Invocation.Safe S t := by
  dsimp [errNoMemory] at hpost
  obtain ⟨-, -, -, ht⟩ := hpost
  rw [ht]
  refine raise_wellFormed hsafe ?_
  intro o ho
  simp at ho


theorem bytesResize_error_owned {E : Env} {s t : Invocation} {a : Args}
    {r : ApiResult} {out : List Arg} {o : ObjId} {n : Int} {e : PyErr}
    (hpost : (bytesResize E).postErr s [.obj (some o), .num n] r out e t) :
    o ∉ t.owned := by
  dsimp [bytesResize] at hpost
  obtain ⟨-, -, ht⟩ := hpost
  subst ht
  simp [Invocation.resizeDiscard, Invocation.raise, List.removeId]

theorem bytesResize_error_dead {E : Env} {s t : Invocation} {a : Args}
    {r : ApiResult} {out : List Arg} {o : ObjId} {n : Int} {e : PyErr}
    (hpost : (bytesResize E).postErr s [.obj (some o), .num n] r out e t) :
    t.heap.live o = false := by
  dsimp [bytesResize] at hpost
  obtain ⟨-, -, ht⟩ := hpost
  subst ht
  unfold Invocation.raise Invocation.resizeDiscard Heap.live
  rw [Heap.lookup_eraseId_self]
  rfl

theorem bytesResize_ok_owned {E : Env} {s t : Invocation} {a : Args}
    {r : ApiResult} {out : List Arg} {o : ObjId} {n : Int}
    (hown : o ∈ s.owned)
    (hpost : (bytesResize E).postOk s [.obj (some o), .num n] r out t) :
    o ∈ t.owned := by
  dsimp [bytesResize] at hpost
  obtain ⟨bt, bt', -, -, -, -, -, -, hown', -, -, -⟩ := hpost
  rw [hown']
  exact hown

theorem getBuffer_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {o : ObjId} {tok flags : Int} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hinv : BufferInvariant s)
    (hpre : (objectGetBuffer E).pre s [.obj (some o), .num tok, .num flags])
    (hpost : (objectGetBuffer E).postOk s [.obj (some o), .num tok, .num flags]
      r out t) :
    Invocation.Safe S t ∧ BufferInvariant t := by
  dsimp [objectGetBuffer] at hpre hpost
  obtain ⟨-, -, hlive, hown, -, htok⟩ := hpre
  obtain ⟨-, -, d, hd, hcontig, -, -, ht⟩ := hpost
  subst ht
  refine ⟨?_, ?_⟩
  · unfold Invocation.acquireBuffer
    exact acquire_wellFormed hsafe hlive hown
  · exact acquireBuffer_preserves_invariant (s := s) (o := o) (tok := tok.toNat)
      (flags := flags.toNat) (d := d) hinv hlive htok hd hcontig

/-- The active-export records compatible with releasing `tok`: the token is
active and no other export shares the released view as view or data owner. -/
def BufferReleaseCompatible (s : Invocation) (tok : Nat) : Prop :=
  ∃ b, lookupBufferToken s tok = some b ∧
    (∀ b' ∈ s.buffers, b'.token ≠ tok →
      b'.viewObj ≠ b.viewObj ∧ b'.descriptor.dataOwner ≠ b.viewObj)

theorem bufferRelease_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {r : ApiResult} {out : List Arg} {vp : Int}
    (hsafe : Invocation.Safe S s)
    (hinv : BufferInvariant s)
    (hcomp : BufferReleaseCompatible s vp.toNat)
    (hpre : (bufferRelease E).pre s [.num vp])
    (hpost : (bufferRelease E).postOk s [.num vp] r out t) :
    Invocation.Safe S t ∧ BufferInvariant t := by
  dsimp [bufferRelease] at hpost
  obtain ⟨-, b, htok, hown, herr, -, -, ht⟩ := hpost
  subst ht
  refine ⟨?_, ?_⟩
  · exact releaseBufferToken_safe hsafe htok hown herr
  · obtain ⟨b2, htok2, hdisj⟩ := hcomp
    have hbEq : b2 = b := lookupBufferToken_unique hinv.1 htok2 htok
    rw [hbEq] at hdisj
    exact releaseBufferToken_preserves_invariant hinv htok
      (fun b' hb' htne => (hdisj b' hb' htne).1)
      (fun b' hb' htne => (hdisj b' hb' htne).2)

theorem buffer_roundtrip_owned {s : Invocation} {o : ObjId} (hfresh : o ∉ s.owned) :
    ((s.acquire o).release o).owned = s.owned := by
  simp only [Invocation.acquire, Invocation.release, List.removeId]
  rw [List.filter_cons_of_neg (by simp)]
  rw [List.filter_eq_self]
  intro x hx
  rw [decide_eq_true_eq]
  intro hxo
  exact hfresh (hxo ▸ hx)

theorem Invocation.referenceCount_le_of_owned_subset {s t : Invocation}
    (hheap : t.heap = s.heap)
    (hsub : ∀ o, o ∈ t.owned → o ∈ s.owned) (x : ObjId) :
    t.referenceCount x ≤ s.referenceCount x := by
  unfold Invocation.referenceCount
  rw [hheap]
  by_cases hx : x ∈ s.owned
  · by_cases hxt : x ∈ t.owned
    · rw [if_pos hx, if_pos hxt]
      omega
    · rw [if_pos hx, if_neg hxt]
      omega
  · have hxt : x ∉ t.owned := fun h => hx (hsub x h)
    rw [if_neg hx, if_neg hxt]
    omega


/-- Replacing the owned set by a duplication-free sublist preserves the
reference discipline; heap, borrows and the error slot are unchanged. -/
theorem Invocation.safe_of_owned_subset {S : Singletons} {s : Invocation} {l : List ObjId}
    (hsafe : Invocation.Safe S s) (hnd : l.Nodup)
    (hsub : ∀ o, o ∈ l → o ∈ s.owned) :
    Invocation.Safe S { s with owned := l } := by
  have hwf := hsafe.1
  have hb := hsafe.borrow
  refine ⟨⟨hwf.heap, ?_, hnd, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [Invocation.exceptionRefsLive] using hwf.exceptionRefsLive
  · rw [List.all_eq_true]
    intro x hx
    exact List.all_eq_true.mp hwf.owned_live x (hsub x hx)
  · exact hwf.borrowed_live
  · rw [List.all_eq_true]
    intro e he
    rw [decide_eq_true_eq]
    have hb0 := List.all_eq_true.mp hwf.bound e he
    rw [decide_eq_true_eq] at hb0
    rcases hb0 with hb0 | hb0
    · left
      exact Nat.le_trans (Invocation.referenceCount_le_of_owned_subset (s := s) (t := { s with owned := l }) rfl hsub e.1) hb0
    · right
      exact hb0
  · exact hb.borrowed_nodup
  · exact hb.borrowed_live
  · rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    exact hb.not_mem_borrowed_of_mem_owned (hsub x hx)

/-- `PyErr_Restore` installs an error whose own references are live and filters
the stolen type/value/traceback references out of the owned set. -/
theorem restore_contract_safe {S : Singletons} {E : Env} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg}
    (hsafe : Invocation.Safe S s)
    (hpre : (errRestore E).pre s a) (hpost : (errRestore E).postOk s a r out t)
    (hlive : ∀ ty e, t = s.restoreFetched ty e →
        ∀ o, o ∈ e.value.toList ++ e.traceback.toList → s.heap.live o = true) :
    Invocation.Safe S t := by
  rcases a with _ | ⟨a1, a2⟩
  · simp [errRestore] at hpost
  · rcases a2 with _ | ⟨a3, a4⟩
    · simp [errRestore] at hpost
    · rcases a4 with _ | ⟨a5, a6⟩
      · simp [errRestore] at hpost
      · rcases a6 with _ | ⟨a7, a8⟩
        · rcases a1 with ⟨ty'⟩ | _
          · rcases a3 with ⟨va⟩ | _
            · rcases a5 with ⟨tb⟩ | _
              · simp only [errRestore] at hpost
                obtain ⟨c, m, ht⟩ := hpost
                subst ht
                let P : ObjId → Bool := fun o => decide (ty' ≠ some o ∧ va ≠ some o ∧ tb ≠ some o)
                have hnd : (s.owned.filter P).Nodup := List.nodup_filter P hsafe.1.owned_nodup
                have hsub : ∀ o, o ∈ s.owned.filter P → o ∈ s.owned :=
                  fun o ho => (List.mem_filter.mp ho).1
                have hs1 : Invocation.Safe S { s with owned := s.owned.filter P } :=
                  Invocation.safe_of_owned_subset (l := s.owned.filter P) hsafe hnd hsub
                have ht2 : s.restoreFetched ty' ⟨c, m, va, tb⟩ =
                    ({ s with owned := s.owned.filter P }).restore (some ⟨c, m, va, tb⟩) := rfl
                rw [ht2]
                apply restore_wellFormed hs1
                intro o ho
                exact hlive ty' ⟨c, m, va, tb⟩ rfl o ho
              · simp [errRestore] at hpost
            · simp [errRestore] at hpost
          · simp [errRestore] at hpost
        · simp [errRestore] at hpost

theorem fetch_errRefs (s : Invocation) :
    s.fetch.err = none ∧ ∀ o, o ∈ s.errRefs → o ∈ s.fetch.owned := by
  refine ⟨rfl, ?_⟩
  intro o ho
  exact List.mem_append_left _ ho

theorem fetch_contract_safe {S : Singletons} {s : Invocation}
    (hsafe : Invocation.Safe S s)
    (hlive : ∀ o, o ∈ s.errRefs → s.heap.live o = true)
    (hfresh : ∀ o, o ∈ s.errRefs → o ∉ s.owned)
    (hbor : ∀ o, o ∈ s.errRefs → o ∉ s.borrowed)
    (hnd : s.errRefs.Nodup)
    (hcount : ErrorRefsCounted s) :
    Invocation.Safe S s.fetch := by
  have hwf := hsafe.1
  have hbnd := hsafe.borrow
  have hnod : (s.errRefs ++ s.owned).Nodup := by
    refine List.nodup_append.mpr ⟨hnd, hwf.owned_nodup, ?_⟩
    intro a ha b hb
    intro hab
    exact hfresh a ha (hab ▸ hb)
  have hliveAll : (s.errRefs ++ s.owned).all (fun o => s.heap.live o) = true := by
    rw [List.all_append]
    refine Bool.and_eq_true_iff.mpr ⟨?_, hwf.owned_live⟩
    rw [List.all_eq_true]
    exact hlive
  refine ⟨⟨hwf.heap, ?_, hnod, hliveAll, hwf.borrowed_live, ?_⟩, ?_, ?_, ?_⟩
  · -- the fetched slot is empty
    show True
    trivial
  · -- the lower bound after the error references become owned
    unfold Invocation.fetch
    rw [List.all_eq_true]
    intro c hc
    rw [decide_eq_true_eq]
    have hpre := List.all_eq_true.mp hwf.bound c hc
    rw [decide_eq_true_eq] at hpre
    by_cases hx : c.1 ∈ s.errRefs
    · have hxo : c.1 ∉ s.owned := hfresh c.1 hx
      have hc' := hcount c.1 hx c.2 (Heap.lookup_eq_some_of_mem hwf.heap.objects_nodup hc)
      rcases hc' with hc' | hc'
      · left
        change (s.fetch.referenceCount c.1 ≤ c.2.refcnt)
        rw [show s.fetch.referenceCount c.1 = s.referenceCount c.1 + 1 from by
          unfold Invocation.referenceCount Invocation.fetch
          simp [List.mem_append, hx, hxo]
          all_goals try omega]
        exact hc'
      · right
        exact hc'
    · rcases hpre with hpre | hpre
      · left
        change (s.fetch.referenceCount c.1 ≤ c.2.refcnt)
        rw [show s.fetch.referenceCount c.1 = s.referenceCount c.1 from by
          unfold Invocation.referenceCount Invocation.fetch
          simp [List.mem_append, hx]]
        exact hpre
      · right
        exact hpre
  · exact hbnd.borrowed_nodup
  · exact hbnd.borrowed_live
  · -- owned/borrowed disjointness
    unfold Invocation.fetch
    rw [List.all_eq_true]
    intro x hx
    rw [decide_eq_true_eq]
    rcases List.mem_append.mp hx with hx | hx
    · exact hbor x hx
    · exact hbnd.not_mem_borrowed_of_mem_owned hx

theorem fetch_restore_roundtrip {s : Invocation} {e : PyErr}
    (herr : s.err = some e) (hdisj : ∀ o, o ∈ s.errRefs → o ∉ s.owned) :
    (s.fetch).restoreFetched none e = s := by
  cases s with
  | mk heap owned borrowed err buffers =>
    simp only [Invocation.fetch, Invocation.restoreFetched, Invocation.errRefs]
    have herr' : err = some e := by simpa using herr
    rw [herr']
    simp only
    rw [List.filter_append]
    have h1 : (e.value.toList ++ e.traceback.toList).filter
        (fun o => decide (none ≠ some o ∧ e.value ≠ some o ∧ e.traceback ≠ some o)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      rw [decide_eq_true_eq]
      intro h
      rcases List.mem_append.mp ha with hv | ht
      · exact h.2.1 (Option.mem_toList.mp hv)
      · exact h.2.2 (Option.mem_toList.mp ht)
    rw [h1, List.nil_append]
    have hownEq : owned.filter
        (fun o => decide (none ≠ some o ∧ e.value ≠ some o ∧ e.traceback ≠ some o)) =
        owned := by
      rw [List.filter_eq_self]
      intro a ha
      simp only [decide_eq_true_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        exact absurd h (by simp)
      · intro hv
        exact hdisj a (by
          simp only [Invocation.errRefs, herr', List.mem_append]
          exact Or.inl (Option.mem_toList.mpr hv)) ha
      · intro ht
        exact hdisj a (by
          simp only [Invocation.errRefs, herr', List.mem_append]
          exact Or.inr (Option.mem_toList.mpr ht)) ha
    rw [hownEq]

theorem asUTF8_readMode (E : Env) :
    (E.unicodeProbe.asciiDetected = true ∧ E.unicodeProbe.unitsDetected = true →
      E.unicodeProbe.readMode = .inPlace) ∧
    (E.unicodeProbe.readMode = .viaInterpreter →
      ¬ (E.unicodeProbe.asciiDetected = true ∧ E.unicodeProbe.unitsDetected = true)) := by
  constructor
  · exact E.unicodeOk.2.2
  · intro hm hd
    unfold UnicodeProbe.readMode at hm
    rw [if_pos hd] at hm
    exact UnicodeReadMode.noConfusion hm

theorem PyObject.hashModelB_of_keyEqual {a b : PyObject}
    (h : a.keyEqualB b = true) : a.hashModelB = b.hashModelB := by
  cases a <;> cases b <;> simp [PyObject.keyEqualB, PyObject.hashModelB] at h ⊢
  case int.int n1 n2 =>
    obtain ⟨hs, hd⟩ := h
    simp [PyLong.toInt, hs, hd]
  case str.str s1 s2 =>
    rw [h]
  case bytes.bytes b1 b2 =>
    simp only [ByteString.size_eq_data]
    rw [h]

theorem hash_contract_value {E : Env} {s t : Invocation} {a : Args}
    {r : ApiResult} {out : List Arg} {o : ObjId}
    (harg : a = [.obj (some o)])
    (hpost : (objectHash E).postOk s a r out t) :
    r = .int (hashScalar (((s.heap.lookup o).map (fun c => c.obj.hashModelB)).getD 0)) := by
  subst harg
  dsimp [objectHash] at hpost
  exact hpost.1

theorem unicodeNew_str_wellFormed {m : Nat} {cps : List Nat}
    (hm : m ≤ 0x10FFFF) (hcps : ∀ c, c ∈ cps → c ≤ m) :
    (PyStr.mk (StrKind.ofMaxChar m) cps).wellFormed := by
  rw [PyStr.wellFormed, PyStr.wellFormedB]
  have hall : cps.all (fun c => decide (c ≤ 0x10FFFF)) = true := by
    rw [List.all_eq_true]
    intro c hc
    exact decide_eq_true (Nat.le_trans (hcps c hc) hm)
  rw [hall, Bool.true_and]
  unfold StrKind.ofMaxChar
  by_cases h1 : m ≤ 0x7F
  · rw [if_pos h1]
    rw [List.all_eq_true]
    intro c hc
    exact decide_eq_true (Nat.le_trans (hcps c hc) (Nat.le_trans h1 (by decide)))
  · rw [if_neg h1]
    by_cases h2 : m ≤ 0xFF
    · rw [if_pos h2]
      rw [List.all_eq_true]
      intro c hc
      exact decide_eq_true (Nat.le_trans (hcps c hc) (Nat.le_trans h2 (by decide)))
    · rw [if_neg h2]
      by_cases h3 : m ≤ 0xFFFF
      · rw [if_pos h3]
        rw [List.all_eq_true]
        intro c hc
        exact decide_eq_true (Nat.le_trans (hcps c hc) (Nat.le_trans h3 (by decide)))
      · rw [if_neg h3]

theorem PyLong.digitsOf_lt (n : Nat) : ∀ d, d ∈ PyLong.digitsOf n → d < 2 ^ 30 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hd
    rw [PyLong.digitsOf] at hd
    by_cases hn : n = 0
    · simp [hn] at hd
    · rw [if_neg hn] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · exact ih (n / 2 ^ 30) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)) d hd

theorem PyLong.digitsOf_ne_nil {n : Nat} (hn : n ≠ 0) :
    PyLong.digitsOf n ≠ [] := by
  rw [PyLong.digitsOf]
  rw [if_neg hn]
  simp

theorem PyLong.digitsOf_getLast {n : Nat} (hn : n ≠ 0) :
    (PyLong.digitsOf n).getLast? ≠ some 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [PyLong.digitsOf]
    rw [if_neg hn]
    have hdivlt : n / 2 ^ 30 < n :=
      Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    by_cases hd : n / 2 ^ 30 = 0
    · have hlt : n < 2 ^ 30 := (Nat.div_eq_zero_iff_lt (by decide)).mp hd
      have hmod : n % 2 ^ 30 = n := Nat.mod_eq_of_lt hlt
      rw [hd]
      simp [PyLong.digitsOf, hmod, hn]
    · have hne := PyLong.digitsOf_ne_nil hd
      have hlast := ih (n / 2 ^ 30) hdivlt hd
      rw [List.getLast?_cons_of_ne_nil hne]
      exact hlast

theorem PyLong.ofNat_wellFormed (n : Nat) : (PyLong.ofNat n).wellFormed := by
  unfold PyLong.ofNat PyLong.wellFormed
  rw [PyLong.wellFormedB]
  by_cases hn : n = 0
  · simp [hn, PyLong.digitsOf]
  · have hne : PyLong.digitsOf n ≠ [] := PyLong.digitsOf_ne_nil hn
    have hlast : (PyLong.digitsOf n).getLast? ≠ some 0 := PyLong.digitsOf_getLast hn
    have hall : (PyLong.digitsOf n).all (fun d => decide (d < 2 ^ 30)) = true := by
      rw [List.all_eq_true]
      intro d hd
      exact decide_eq_true (PyLong.digitsOf_lt n d hd)
    simp [hn, hne, hlast, hall]

theorem PyLong.ofInt_wellFormed (v : Int) : (PyLong.ofInt v).wellFormed := by
  unfold PyLong.ofInt
  by_cases h : 0 ≤ v
  · rw [if_pos h]
    exact PyLong.ofNat_wellFormed v.toNat
  · rw [if_neg h]
    have hv : v ≠ 0 := by omega
    have hpos : 0 < v.natAbs := Int.natAbs_pos.mpr hv
    have hne : PyLong.digitsOf v.natAbs ≠ [] :=
      PyLong.digitsOf_ne_nil (Nat.pos_iff_ne_zero.mp hpos)
    have hlast : (PyLong.digitsOf v.natAbs).getLast? ≠ some 0 :=
      PyLong.digitsOf_getLast (Nat.pos_iff_ne_zero.mp hpos)
    have hall : (PyLong.digitsOf v.natAbs).all (fun d => decide (d < 2 ^ 30)) = true := by
      rw [List.all_eq_true]
      intro d hd
      exact decide_eq_true (PyLong.digitsOf_lt v.natAbs d hd)
    unfold PyLong.wellFormed
    rw [PyLong.wellFormedB]
    simp only [Bool.and_eq_true]
    refine ⟨⟨hall, ?_⟩, ?_⟩
    · simp [hne]
    · simp [hne, hlast]

theorem longFromLongLong_wellFormed {E : Env} {v : Int} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg}
    (harg : a = [.num v])
    (hpost : (longFromLongLong E).postOk s a r out t) :
    ∃ o n, r = .newRef o ∧ CellIs t o (.int n) ∧ n.wellFormed := by
  subst harg
  dsimp [longFromLongLong] at hpost
  obtain ⟨⟨o, hr, _, _, _, ht⟩, -⟩ := hpost
  subst ht
  refine ⟨o, PyLong.ofInt v, hr, ?_, PyLong.ofInt_wellFormed v⟩
  unfold CellIs Invocation.alloc
  refine ⟨{ obj := .int (PyLong.ofInt v), refcnt := 1, immortal := false }, ?_, rfl⟩
  rw [Heap.lookup_append_of_none]
  · simp
  · exact Heap.lookup_eq_none_of_not_mem_objects ‹o ∉ s.heap.objects›

theorem longFromUnsigned_wellFormed {E : Env} {v : Int} {s t : Invocation}
    {a : Args} {r : ApiResult} {out : List Arg}
    (harg : a = [.num v])
    (hpost : (longFromUnsigned E).postOk s a r out t) :
    ∃ o n, r = .newRef o ∧ CellIs t o (.int n) ∧ n.wellFormed := by
  subst harg
  dsimp [longFromUnsigned] at hpost
  obtain ⟨⟨o, hr, hfresh, _, _, ht⟩, -⟩ := hpost
  subst ht
  refine ⟨o, PyLong.ofNat v.toNat, hr, ?_, PyLong.ofNat_wellFormed v.toNat⟩
  unfold CellIs Invocation.alloc
  refine ⟨{ obj := .int (PyLong.ofNat v.toNat), refcnt := 1, immortal := false }, ?_, rfl⟩
  rw [Heap.lookup_append_of_none]
  · simp
  · exact Heap.lookup_eq_none_of_not_mem_objects hfresh

end Zjson.CPython
