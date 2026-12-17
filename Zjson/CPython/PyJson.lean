/-
The Python object graph denoted by a `Json.Value`: heap denotation, the graph
invariants the supported subset needs, the value relation, and its determinism,
encodability and round-trip consequences.

The graph is the C1 storage universe (`Object`/`Heap`): a singleton triple, an
association-list heap, and a root id.  `Denote` is a relation over heap ids, not
a recursion over the value tree, so sharing and container edges are heap
references.  `GraphOk` states the exact supported graph: C1's `WellFormed`
invariant plus the five conditions C1 does not provide — a live root, a supplied
ranking (acyclicity), the payload policy (finite floats, RFC 7493 characters,
decodable bytes), `str` dict keys, and the absence of `.other`.

The float decimal rendering is an interface field (`FloatText`), not a claim:
this module states that a finite float renders to an RFC 8259 number and makes
no shortest-round-trip or platform-agreement assertion.  The `bytes` payload is
a JSON string through an RFC 3629 decoder whose clauses mirror E1's
`Utf8Char`, so overlongs, surrogates and values above U+10FFFF are rejected by
construction.

Everything here is a statement item: it makes no CPython construction or
refinement claim, and it names no C6 option, adapter or default.
-/
import Zjson.CPython.Object
import Zjson.CPython.Heap
import LeanLLVM.JSON.Spec
import LeanLLVM.JSON.Utf8
import Zjson.JsonCodec.Encode
import Zjson.JsonCodec.Decode
import Zjson.JsonCodec.Laws

set_option autoImplicit false

namespace Zjson.CPython

open LeanLLVM.JSON
open ByteString

/-- The "Python object graph" as plain data: static singleton ids, a heap and
one root.  No invocation state, refcount bookkeeping or error slot. -/
structure PyJson where
  singletons : Singletons
  heap : Heap
  root : ObjId

/-! ### Heap denotation and ranking -/

/-- The heap cell for `o` denotes exactly `k`. -/
def Heap.denotes (h : Heap) (o : ObjId) (k : PyObject) : Prop :=
  ∃ e : HeapObject, h.lookup o = some e ∧ e.obj = k

/-- Introduction form: a successful lookup of a cell holding `k`. -/
theorem Heap.denotes_lookup {h : Heap} {o : ObjId} {e : HeapObject} {k : PyObject}
    (hl : h.lookup o = some e) (he : e.obj = k) : h.denotes o k :=
  ⟨e, hl, he⟩

/-- Denotation is functional: one id denotes at most one object. -/
theorem Heap.denotes_functional {h : Heap} {o : ObjId} {k k' : PyObject}
    (h₁ : h.denotes o k) (h₂ : h.denotes o k') : k = k' := by
  obtain ⟨e₁, hl₁, he₁⟩ := h₁
  obtain ⟨e₂, hl₂, he₂⟩ := h₂
  rw [hl₁] at hl₂
  cases hl₂
  rw [← he₁, he₂]

/-- A successful lookup is a heap row. -/
theorem Heap.row_mem_of_lookup {h : Heap} {o : ObjId} {e : HeapObject}
    (hl : h.lookup o = some e) : (o, e) ∈ h := by
  induction h with
  | nil => simp [Heap.lookup] at hl
  | cons p rest ih =>
      obtain ⟨i, e'⟩ := p
      simp only [Heap.lookup] at hl
      split at hl
      · rename_i hio
        injection hl with he
        subst he
        subst hio
        exact List.mem_cons_self
      · rename_i hio
        exact List.mem_cons_of_mem _ (ih hl)

/-- A heap row's id is live. -/
theorem Heap.live_of_row_mem {h : Heap} {e : ObjId × HeapObject} (he : e ∈ h) :
    h.live e.1 = true := by
  revert he
  induction h with
  | nil => intro he; simp at he
  | cons p rest ih =>
      obtain ⟨i, e'⟩ := p
      intro he
      rcases List.mem_cons.mp he with rfl | hmem
      · simp [Heap.live, Heap.lookup]
      · simp only [Heap.live, Heap.lookup]
        split
        · rfl
        · exact ih hmem

/-- Every child edge strictly decreases the supplied rank. -/
def Heap.RankedB (h : Heap) (rank : ObjId → Nat) : Bool :=
  h.all (fun e => e.2.obj.children.all (fun c => decide (rank c < rank e.1)))

/-- Acyclicity as "some ranking exists": C1 states no acyclicity, so the
caller supplies the witness. -/
def Heap.Ranked (h : Heap) : Prop := ∃ rank : ObjId → Nat, h.RankedB rank = true

/-- A container edge as a heap relation. -/
def Heap.Edge (h : Heap) (a b : ObjId) : Prop :=
  ∃ e : HeapObject, h.lookup a = some e ∧ b ∈ e.obj.children

/-- Edge introduction from a looked-up cell's children. -/
theorem Heap.edge_of_lookup {h : Heap} {a b : ObjId} {e : HeapObject}
    (hl : h.lookup a = some e) (hb : b ∈ e.obj.children) : h.Edge a b :=
  ⟨e, hl, hb⟩

/-- Reachability along container edges. -/
inductive Heap.Reaches (h : Heap) : ObjId → ObjId → Prop where
  | refl (o : ObjId) : Heap.Reaches h o o
  | head {a b c : ObjId} : Heap.Edge h a b → Heap.Reaches h b c → Heap.Reaches h a c

/-- A rank decreases across an edge. -/
theorem Heap.edge_rank_lt {h : Heap} {rank : ObjId → Nat}
    (hr : h.RankedB rank = true) {a b : ObjId} (he : h.Edge a b) :
    rank b < rank a := by
  obtain ⟨e, hl, hb⟩ := he
  have hrow : (a, e) ∈ h := Heap.row_mem_of_lookup hl
  have hall : e.obj.children.all (fun c => decide (rank c < rank a)) = true := by
    have := (List.all_eq_true.mp hr) (a, e) hrow
    simpa using this
  exact of_decide_eq_true ((List.all_eq_true.mp hall) b hb)

/-- Rank is non-increasing along a walk. -/
theorem Heap.Reaches.rank_le {h : Heap} {rank : ObjId → Nat}
    (hr : h.RankedB rank = true) {a b : ObjId} (hra : h.Reaches a b) :
    rank b ≤ rank a := by
  induction hra with
  | refl => exact Nat.le_refl _
  | head he _ ih =>
      exact Nat.le_trans ih (Nat.le_of_lt (Heap.edge_rank_lt hr he))

/-- Rank strictly decreases along a nonempty walk. -/
theorem Heap.Reaches.rank_lt {h : Heap} {rank : ObjId → Nat}
    (hr : h.RankedB rank = true) {a b : ObjId} (hra : h.Reaches a b) (hne : a ≠ b) :
    rank b < rank a := by
  revert hne
  induction hra with
  | refl => intro hne; exact absurd rfl hne
  | head he hrec _ =>
      intro _
      exact Nat.lt_of_le_of_lt (Heap.Reaches.rank_le hr hrec) (Heap.edge_rank_lt hr he)

/-- A ranked heap has no positive-length reachability cycle. -/
theorem Heap.Ranked.no_cycle {h : Heap} (hr : h.Ranked) {a b : ObjId}
    (he : h.Edge a b) (hrec : h.Reaches b a) : False := by
  obtain ⟨rank, hrk⟩ := hr
  have h1 : rank b < rank a := Heap.edge_rank_lt hrk he
  have h2 : rank a ≤ rank b := Heap.Reaches.rank_le hrk hrec
  omega

/-- A ranked heap has no self-edge. -/
theorem Heap.Ranked.no_selfEdge {h : Heap} (hr : h.Ranked) {a : ObjId}
    (he : h.Edge a a) : False :=
  hr.no_cycle he (Heap.Reaches.refl a)

/-- Every heap cell is reachable from the root: the heap holds nothing the
denotation ignores.  Stated over the heap's rows because a `∀ o` over ids is
stuck on a variable id, while `∈` enumerates a concrete heap. -/
def Heap.Compact (h : Heap) (root : ObjId) : Prop :=
  ∀ e : ObjId × HeapObject, e ∈ h → h.Reaches root e.1

/-! ### UTF-8 decoding of `bytes` payloads -/

/-- An RFC 3629 decoder, clause for clause with E1's `Utf8Char`: it rejects
overlongs, surrogates, values above U+10FFFF, truncated sequences and `C0`/`C1`/
`F5`+ lead bytes. -/
def PyJson.utf8DecodeList : List UInt8 → Option (List Nat)
  | [] => some []
  | b0 :: rest =>
      if b0 < 0x80 then
        (PyJson.utf8DecodeList rest).map (fun cs => b0.toNat :: cs)
      else if 0xC2 ≤ b0 ∧ b0 ≤ 0xDF then
        match rest with
        | b1 :: rest' =>
            if 0x80 ≤ b1 ∧ b1 ≤ 0xBF then
              (PyJson.utf8DecodeList rest').map
                (fun cs => ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)) :: cs)
            else none
        | [] => none
      else if 0xE0 ≤ b0 ∧ b0 ≤ 0xEF then
        match rest with
        | b1 :: b2 :: rest' =>
            if b0 = 0xE0 then
              if 0xA0 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
                (PyJson.utf8DecodeList rest').map
                  (fun cs => ((b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) :: cs)
              else none
            else if b0 = 0xED then
              if 0x80 ≤ b1 ∧ b1 ≤ 0x9F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
                (PyJson.utf8DecodeList rest').map
                  (fun cs => (0xD000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) :: cs)
              else none
            else
              if 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF then
                (PyJson.utf8DecodeList rest').map
                  (fun cs => ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 +
                    (b2.toNat - 0x80)) :: cs)
              else none
        | _ => none
      else if 0xF0 ≤ b0 ∧ b0 ≤ 0xF4 then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            if b0 = 0xF0 then
              if 0x90 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  0x80 ≤ b3 ∧ b3 ≤ 0xBF then
                (PyJson.utf8DecodeList rest').map
                  (fun cs => ((b1.toNat - 0x80) * 0x1000 + (b2.toNat - 0x80) * 0x40 +
                    (b3.toNat - 0x80)) :: cs)
              else none
            else if b0 = 0xF4 then
              if 0x80 ≤ b1 ∧ b1 ≤ 0x8F ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  0x80 ≤ b3 ∧ b3 ≤ 0xBF then
                (PyJson.utf8DecodeList rest').map
                  (fun cs => (0x100000 + (b1.toNat - 0x80) * 0x1000 +
                    (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) :: cs)
              else none
            else
              if 0x80 ≤ b1 ∧ b1 ≤ 0xBF ∧ 0x80 ≤ b2 ∧ b2 ≤ 0xBF ∧
                  0x80 ≤ b3 ∧ b3 ≤ 0xBF then
                (PyJson.utf8DecodeList rest').map
                  (fun cs => ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
                    (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) :: cs)
              else none
        | _ => none
      else none

/-- The `Bytes` entry point; `bs.data.toList` is the vendor's transparent view,
so a literal decodes definitionally. -/
def PyJson.utf8Decode (bs : Bytes) : Option (List Nat) :=
  PyJson.utf8DecodeList bs.data.toList

/-- The list-level decoder accepts only complete UTF-8 characters. -/
theorem PyJson.utf8DecodeList_sound : ∀ (l : List UInt8) (cs : List Nat),
    PyJson.utf8DecodeList l = some cs → Utf8Spans (literal l) empty := by
  have main : ∀ (n : Nat) (l : List UInt8), l.length = n →
      ∀ cs, PyJson.utf8DecodeList l = some cs → Utf8Spans (literal l) empty := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l hl cs h
      cases l with
      | nil =>
          simp only [PyJson.utf8DecodeList, Option.some.injEq] at h
          subst h
          exact Utf8Spans.nil empty
      | cons b0 rest =>
        cases rest with
        | nil =>
            rw [PyJson.utf8DecodeList.eq_3] at h
            split at h
            · rename_i h1
              rw [ByteString.literal_cons]
              exact Utf8Spans.char (Utf8Char.one h1) (Utf8Spans.nil empty)
            · repeat' split at h
              all_goals simp at h
        | cons b1 rest' =>
            rw [PyJson.utf8DecodeList.eq_2] at h
            split at h
            · rename_i h1
              cases hd : PyJson.utf8DecodeList (b1 :: rest') with
              | none => rw [hd] at h; cases h
              | some cs' =>
                  rw [ByteString.literal_cons, ByteString.literal_cons]
                  exact Utf8Spans.char (Utf8Char.one h1)
                    (ih (b1 :: rest').length (by
                      simp only [List.length_cons] at hl ⊢; omega)
                      (b1 :: rest') rfl cs' hd)
            · split at h
              · rename_i h2
                split at h
                · rename_i h3
                  cases hd : PyJson.utf8DecodeList rest' with
                  | none => rw [hd] at h; cases h
                  | some cs' =>
                      rw [ByteString.literal_cons, ByteString.literal_cons]
                      exact Utf8Spans.char (Utf8Char.two h2.1 h2.2 h3.1 h3.2)
                        (ih rest'.length (by
                          simp only [List.length_cons] at hl ⊢; omega)
                          rest' rfl cs' hd)
                · cases h
              · split at h
                · rename_i h3
                  cases rest' with
                  | nil => simp at h
                  | cons b2 rest2 =>
                      dsimp only at h
                      split at h
                      · rename_i hb
                        subst hb
                        split at h
                        · rename_i hc
                          cases hd : PyJson.utf8DecodeList rest2 with
                          | none => rw [hd] at h; cases h
                          | some cs' =>
                              rw [ByteString.literal_cons, ByteString.literal_cons,
                                ByteString.literal_cons]
                              exact Utf8Spans.char
                                (Utf8Char.three₀ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
                                (ih rest2.length (by
                                  simp only [List.length_cons] at hl ⊢; omega)
                                  rest2 rfl cs' hd)
                        · cases h
                      · rename_i hb0
                        split at h
                        · rename_i hb
                          subst hb
                          split at h
                          · rename_i hc
                            cases hd : PyJson.utf8DecodeList rest2 with
                            | none => rw [hd] at h; cases h
                            | some cs' =>
                                rw [ByteString.literal_cons, ByteString.literal_cons,
                                  ByteString.literal_cons]
                                exact Utf8Spans.char
                                  (Utf8Char.three₂ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
                                  (ih rest2.length (by
                                    simp only [List.length_cons] at hl ⊢; omega)
                                    rest2 rfl cs' hd)
                          · cases h
                        · rename_i hbED
                          split at h
                          · rename_i hc
                            cases hd : PyJson.utf8DecodeList rest2 with
                            | none => rw [hd] at h; cases h
                            | some cs' =>
                                rw [ByteString.literal_cons, ByteString.literal_cons,
                                  ByteString.literal_cons]
                                by_cases hle : b0 ≤ 0xEC
                                · exact Utf8Spans.char
                                    (Utf8Char.three₁ (by
                                      show (0xE1 : UInt8).toNat ≤ b0.toNat
                                      have h0 : (0xE0 : UInt8).toNat ≤ b0.toNat := h3.1
                                      have hv0 : (0xE0 : UInt8).toNat = 224 := rfl
                                      have hv1 : (0xE1 : UInt8).toNat = 225 := rfl
                                      have hne : b0.toNat ≠ 0xE0 :=
                                        fun hh => hb0 (UInt8.toNat_inj.mp (by simpa using hh))
                                      omega) hle hc.1 hc.2.1
                                      hc.2.2.1 hc.2.2.2)
                                    (ih rest2.length (by
                                      simp only [List.length_cons] at hl ⊢; omega)
                                      rest2 rfl cs' hd)
                                · exact Utf8Spans.char
                                    (Utf8Char.three₃ (by
                                      show (0xEE : UInt8).toNat ≤ b0.toNat
                                      have h0 : (0xE0 : UInt8).toNat ≤ b0.toNat := h3.1
                                      have hv0 : (0xE0 : UInt8).toNat = 224 := rfl
                                      have hvE : (0xEE : UInt8).toNat = 238 := rfl
                                      have hvEF : (0xEF : UInt8).toNat = 239 := rfl
                                      have hvEC : (0xEC : UInt8).toNat = 236 := rfl
                                      have hne0 : b0.toNat ≠ 0xE0 :=
                                        fun hh => hb0 (UInt8.toNat_inj.mp (by simpa using hh))
                                      have hneED : b0.toNat ≠ 0xED :=
                                        fun hh => hbED (UInt8.toNat_inj.mp (by simpa using hh))
                                      have hgt : ¬ b0.toNat ≤ 0xEC := fun hh => hle hh
                                      omega) h3.2 hc.1
                                      hc.2.1 hc.2.2.1 hc.2.2.2)
                                    (ih rest2.length (by
                                      simp only [List.length_cons] at hl ⊢; omega)
                                      rest2 rfl cs' hd)
                          · cases h
                · split at h
                  · rename_i h3
                    cases rest' with
                    | nil => simp at h
                    | cons b2 rest2 =>
                      cases rest2 with
                      | nil => simp at h
                      | cons b3 rest3 =>
                        dsimp only at h
                        split at h
                        · rename_i hb
                          subst hb
                          split at h
                          · rename_i hc
                            cases hd : PyJson.utf8DecodeList rest3 with
                            | none => rw [hd] at h; cases h
                            | some cs' =>
                                rw [ByteString.literal_cons, ByteString.literal_cons,
                                  ByteString.literal_cons, ByteString.literal_cons]
                                exact Utf8Spans.char
                                  (Utf8Char.four₀ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
                                    hc.2.2.2.2.1 hc.2.2.2.2.2)
                                  (ih rest3.length (by
                                    simp only [List.length_cons] at hl ⊢; omega)
                                    rest3 rfl cs' hd)
                          · cases h
                        · rename_i hbF0
                          split at h
                          · rename_i hb
                            subst hb
                            split at h
                            · rename_i hc
                              cases hd : PyJson.utf8DecodeList rest3 with
                              | none => rw [hd] at h; cases h
                              | some cs' =>
                                  rw [ByteString.literal_cons, ByteString.literal_cons,
                                    ByteString.literal_cons, ByteString.literal_cons]
                                  exact Utf8Spans.char
                                    (Utf8Char.four₂ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
                                      hc.2.2.2.2.1 hc.2.2.2.2.2)
                                    (ih rest3.length (by
                                      simp only [List.length_cons] at hl ⊢; omega)
                                      rest3 rfl cs' hd)
                            · cases h
                          · rename_i hbF4
                            split at h
                            · rename_i hc
                              cases hd : PyJson.utf8DecodeList rest3 with
                              | none => rw [hd] at h; cases h
                              | some cs' =>
                                  rw [ByteString.literal_cons, ByteString.literal_cons,
                                    ByteString.literal_cons, ByteString.literal_cons]
                                  exact Utf8Spans.char
                                    (Utf8Char.four₁ (by
                                      show (0xF1 : UInt8).toNat ≤ b0.toNat
                                      have h0 : (0xF0 : UInt8).toNat ≤ b0.toNat := h3.1
                                      have hv0 : (0xF0 : UInt8).toNat = 240 := rfl
                                      have hv1 : (0xF1 : UInt8).toNat = 241 := rfl
                                      have hne : b0.toNat ≠ 0xF0 :=
                                        fun hh => hbF0 (UInt8.toNat_inj.mp (by simpa using hh))
                                      omega) (by
                                      show b0.toNat ≤ (0xF3 : UInt8).toNat
                                      have h4 : b0.toNat ≤ 0xF4 := h3.2
                                      have hv3 : (0xF3 : UInt8).toNat = 243 := rfl
                                      have hv4 : (0xF4 : UInt8).toNat = 244 := rfl
                                      have hne : b0.toNat ≠ 0xF4 :=
                                        fun hh => hbF4 (UInt8.toNat_inj.mp (by simpa using hh))
                                      omega) hc.1 hc.2.1
                                      hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2)
                                    (ih rest3.length (by
                                      simp only [List.length_cons] at hl ⊢; omega)
                                      rest3 rfl cs' hd)
                            · cases h
                  · cases h
  intro l cs h
  exact main l.length l rfl cs h

/-- Accepted bytes are complete UTF-8 characters in E1's sense. -/
theorem PyJson.utf8Decode_sound {bs : Bytes} {cs : List Nat}
    (h : PyJson.utf8Decode bs = some cs) : Utf8Chars bs := by
  unfold PyJson.utf8Decode at h
  have h' := PyJson.utf8DecodeList_sound bs.data.toList cs h
  rw [ByteString.literal_data_toList] at h'
  exact h'

/-- The decoder is a partial function. -/
theorem PyJson.utf8Decode_deterministic {bs : Bytes} {cs cs' : List Nat}
    (h₁ : PyJson.utf8Decode bs = some cs) (h₂ : PyJson.utf8Decode bs = some cs') :
    cs = cs' := by
  unfold PyJson.utf8Decode at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-! ### String and bytes character conditions -/

/-- The RFC 7493 §2.1 character policy on a `str` payload. -/
def PyStr.charsAllowedB (s : PyStr) : Bool :=
  s.codePoints.all (fun c => decide (CharAllowed c))

@[reducible] def PyStr.charsAllowed (s : PyStr) : Prop := s.charsAllowedB = true

/-- Elimination form: every code point of an allowed string is allowed. -/
theorem PyStr.charsAllowed_codePoints {s : PyStr} (h : s.charsAllowed) :
    ∀ c ∈ s.codePoints, CharAllowed c := by
  have h' : s.codePoints.all (fun c => decide (CharAllowed c)) = true := h
  exact fun c hc => of_decide_eq_true ((List.all_eq_true.mp h') c hc)

/-- `charsAllowed` implies C1's no-unpaired-surrogate condition. -/
theorem PyStr.scalarOnly_of_charsAllowed {s : PyStr} (h : s.charsAllowed) :
    s.scalarOnly := by
  show s.scalarOnlyB = true
  apply List.all_eq_true.mpr
  intro c hc
  exact decide_eq_true (PyStr.charsAllowed_codePoints h c hc).1.2

/-- The single check that decodes `bytes` and applies the character policy;
invalid UTF-8 is `false`, not a replacement character. -/
def PyJson.bytesCharsAllowedB (b : Bytes) : Bool :=
  match PyJson.utf8Decode b with
  | some cs => cs.all (fun c => decide (CharAllowed c))
  | none => false

/-- Elimination form for a decoded, character-allowed `bytes` payload. -/
theorem PyJson.bytesCharsAllowed_decode {b : Bytes} {cs : List Nat}
    (hb : PyJson.bytesCharsAllowedB b = true)
    (hd : PyJson.utf8Decode b = some cs) :
    ∀ c ∈ cs, CharAllowed c := by
  simp only [PyJson.bytesCharsAllowedB, hd] at hb
  exact fun c hc => of_decide_eq_true ((List.all_eq_true.mp hb) c hc)

/-! ### Integer decimal lexeme -/

/-- Base-2³⁰ little-endian limbs read as a natural number. -/
def PyLong.limbValue : List Nat → Nat → Nat
  | [], _ => 0
  | d :: ds, w => d * w + PyLong.limbValue ds (w * 2 ^ 30)

/-- The mathematical value of a normalized long. -/
def PyLong.value (n : PyLong) : Nat := PyLong.limbValue n.digits 1

/-- Decimal digits, most significant first, no leading zero; a structural
recursion so the digit lemmas are ordinary inductions. -/
def PyJson.decDigits : Nat → Bytes
  | 0 => empty
  | n + 1 => PyJson.decDigits ((n + 1) / 10) ++
      (UInt8.ofNat (0x30 + (n + 1) % 10) +: empty)
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos _) (by decide)

/-- `UInt8.ofNat` is monotone below 256. -/
theorem PyJson.u8_le_ofNat_ofNat {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 8) :
    (UInt8.ofNat a : UInt8) ≤ UInt8.ofNat b := by
  show a % 2 ^ 8 ≤ b % 2 ^ 8
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  exact hab

/-- The byte spelling of a decimal digit is a digit. -/
theorem PyJson.isDigitB_ofNat_digit {k : Nat} (h : k < 10) :
    IsDigitB (UInt8.ofNat (0x30 + k)) = true := by
  have hlow : (0x30 : UInt8) ≤ UInt8.ofNat (0x30 + k) := by
    simpa using PyJson.u8_le_ofNat_ofNat (a := 0x30) (b := 0x30 + k) (by omega) (by omega)
  have hhigh : UInt8.ofNat (0x30 + k) ≤ (0x39 : UInt8) := by
    simpa using PyJson.u8_le_ofNat_ofNat (a := 0x30 + k) (b := 0x39) (by omega) (by omega)
  simp only [IsDigitB, Bool.and_eq_true]
  exact ⟨decide_eq_true hlow, decide_eq_true hhigh⟩

/-- `1*DIGIT` is closed under concatenation. -/
theorem Digits.append {x y : Bytes} (hx : Digits x) (hy : Digits y) : Digits (x ++ y) := by
  induction hx with
  | one hd =>
      rw [ByteString.cons_append, ByteString.empty_append]
      exact Digits.more hd hy
  | more hd _ ih =>
      rw [ByteString.cons_append]
      exact Digits.more hd ih

/-- `1*DIGIT` is `*DIGIT`. -/
theorem Digits.toDigits0 {bs : Bytes} (h : Digits bs) : Digits0 bs := by
  induction h with
  | one hd => exact Digits0.more hd Digits0.nil
  | more hd _ ih => exact Digits0.more hd ih

/-- `*DIGIT` is closed under concatenation. -/
theorem Digits0.append {x y : Bytes} (hx : Digits0 x) (hy : Digits0 y) :
    Digits0 (x ++ y) := by
  induction hx with
  | nil => rw [ByteString.empty_append]; exact hy
  | more hd _ ih =>
      rw [ByteString.cons_append]
      exact Digits0.more hd ih

/-- A nonzero natural's rendering is `1*DIGIT`. -/
theorem PyJson.decDigits_digits {n : Nat} (h : n ≠ 0) : Digits (PyJson.decDigits n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => exact absurd rfl h
      | succ m =>
          simp only [PyJson.decDigits]
          have hlt : (m + 1) / 10 < m + 1 :=
            Nat.div_lt_self (Nat.succ_pos m) (by decide)
          have hmod : (m + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
          by_cases hk : (m + 1) / 10 = 0
          · rw [hk, PyJson.decDigits.eq_1, ByteString.empty_append]
            exact Digits.one (PyJson.isDigitB_ofNat_digit hmod)
          · exact Digits.append (ih ((m + 1) / 10) hlt hk)
              (Digits.one (PyJson.isDigitB_ofNat_digit hmod))

/-- A nonzero natural's rendering decomposes into a leading nonzero digit and a
(possibly empty) digit tail. -/
theorem PyJson.decDigits_decomp {n : Nat} (h : n ≠ 0) :
    ∃ (b : UInt8) (rest : Bytes), PyJson.decDigits n = b +: rest ∧ Digits0 rest ∧
      0x31 ≤ b ∧ b ≤ 0x39 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => exact absurd rfl h
      | succ m =>
          simp only [PyJson.decDigits]
          have hlt : (m + 1) / 10 < m + 1 :=
            Nat.div_lt_self (Nat.succ_pos m) (by decide)
          have hmod : (m + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
          by_cases hk : (m + 1) / 10 = 0
          · rw [hk, PyJson.decDigits.eq_1, ByteString.empty_append]
            have hk0 : m + 1 < 10 := by
              rcases Nat.div_eq_zero_iff.mp hk with h0 | hlt'
              · omega
              · exact hlt'
            have hmod' : (m + 1) % 10 = m + 1 := Nat.mod_eq_of_lt hk0
            refine ⟨UInt8.ofNat (0x30 + (m + 1) % 10), empty, rfl, Digits0.nil, ?_, ?_⟩
            · rw [hmod']
              simpa using PyJson.u8_le_ofNat_ofNat (a := 0x31) (b := 0x30 + (m + 1))
                (by omega) (by omega)
            · rw [hmod']
              simpa using PyJson.u8_le_ofNat_ofNat (a := 0x30 + (m + 1)) (b := 0x39)
                (by omega) (by omega)
          · obtain ⟨b, rest, hb, hrest, h1, h2⟩ := ih ((m + 1) / 10) hlt hk
            refine ⟨b, rest ++ (UInt8.ofNat (0x30 + (m + 1) % 10) +: empty), ?_,
              Digits0.append hrest
                (Digits0.more (PyJson.isDigitB_ofNat_digit hmod) Digits0.nil), h1, h2⟩
            rw [hb, ByteString.cons_append]

/-- A nonzero natural's rendering starts with a nonzero digit. -/
theorem PyJson.decDigits_head {n : Nat} (h : n ≠ 0) :
    ∃ (b : UInt8) (rest : Bytes), PyJson.decDigits n = b +: rest ∧ 0x31 ≤ b ∧ b ≤ 0x39 := by
  obtain ⟨b, rest, hb, _, h1, h2⟩ := PyJson.decDigits_decomp h
  exact ⟨b, rest, hb, h1, h2⟩

/-- The RFC `int` production: exactly `0`, or a nonzero rendering. -/
def PyJson.decimalText (n : Nat) : Bytes :=
  if n = 0 then literal [0x30] else PyJson.decDigits n

/-- The deterministic decimal lexeme, with the RFC's optional minus. -/
def PyLong.lexeme (n : PyLong) : Bytes :=
  match n.sign with
  | .negative => 0x2D +: PyJson.decimalText n.value
  | .zero     => PyJson.decimalText n.value
  | .positive => PyJson.decimalText n.value

/-- The RFC `int` production of a natural's decimal text. -/
theorem PyJson.intPart_decimalText (v : Nat) : IntPart (PyJson.decimalText v) := by
  unfold PyJson.decimalText
  split
  · exact IntPart.zero
  · rename_i hv
    obtain ⟨b, rest, hb, hrest, h1, h2⟩ := PyJson.decDigits_decomp hv
    rw [hb]
    exact IntPart.lead h1 h2 hrest

/-- Every long's lexeme is an RFC 8259 number (unconditional: `-0` is in the
grammar). -/
theorem PyLong.lexeme_rfcNumber (n : PyLong) : RfcNumber n.lexeme := by
  unfold PyLong.lexeme
  cases n.sign with
  | negative => exact RfcNumber.neg (NumBody.plain (PyJson.intPart_decimalText n.value))
  | zero => exact RfcNumber.pos (NumBody.plain (PyJson.intPart_decimalText n.value))
  | positive => exact RfcNumber.pos (NumBody.plain (PyJson.intPart_decimalText n.value))

/-! ### Graph structure and invariants -/

/-- The f64 renderer as an interface: a finite float renders to an RFC number.
No binary64→decimal algorithm and no round-trip claim is made here. -/
structure FloatText where
  render : Float → Bytes
  rfc : ∀ f : Float, f.isFinite = true → RfcNumber (render f)

/-- The per-cell payload exclusion check: finite floats, allowed string code
points, decodable and allowed bytes. -/
def PyObject.jsonPayloadB : PyObject → Bool
  | .float f => f.isFinite
  | .str s => s.charsAllowedB
  | .bytes b => PyJson.bytesCharsAllowedB b
  | _ => true

/-- The heap-wide payload check. -/
def Heap.JsonPayloads (h : Heap) : Bool :=
  h.all (fun e => e.2.obj.jsonPayloadB)

/-- No cell is an exact-type `.other`. -/
def Heap.NoOther (h : Heap) : Bool :=
  h.all (fun e => decide (e.2.obj.kind ≠ .other))

/-- Every dict entry's key cell is a `str`. -/
def Heap.DictKeysStr (h : Heap) : Bool :=
  h.all (fun e => e.2.obj.dictEntries.all (fun p =>
    match h.lookup p.1 with
    | some ke => decide (ke.obj.kind = .str)
    | none => false))

/-- Payload elimination for a looked-up cell. -/
theorem Heap.jsonPayload_of_lookup {h : Heap} (hp : h.JsonPayloads = true)
    {o : ObjId} {e : HeapObject} (hl : h.lookup o = some e) :
    e.obj.jsonPayloadB = true := by
  have hrow : (o, e) ∈ h := Heap.row_mem_of_lookup hl
  have := (List.all_eq_true.mp hp) (o, e) hrow
  simpa using this

/-- `.other` exclusion in elimination form. -/
theorem Heap.noOther_of_lookup {h : Heap} (hn : h.NoOther = true)
    {o : ObjId} {e : HeapObject} (hl : h.lookup o = some e) : e.obj.kind ≠ .other := by
  have hrow : (o, e) ∈ h := Heap.row_mem_of_lookup hl
  have := of_decide_eq_true ((List.all_eq_true.mp hn) (o, e) hrow)
  simpa using this

/-- Dict key check in elimination form. -/
theorem Heap.dictKeysStr_of_lookup {h : Heap} (hk : h.DictKeysStr = true)
    {o : ObjId} {e : HeapObject} (hl : h.lookup o = some e) :
    e.obj.dictEntries.all (fun p =>
      match h.lookup p.1 with
      | some ke => decide (ke.obj.kind = .str)
      | none => false) = true := by
  have hrow : (o, e) ∈ h := Heap.row_mem_of_lookup hl
  have := (List.all_eq_true.mp hk) (o, e) hrow
  simpa using this

/-- The exact supported graph: C1's type invariant plus acyclicity, the payload
policy, `str` dict keys, no `.other`, and a live root. -/
structure PyJson.GraphOk (x : PyJson) : Prop where
  wellFormed : Heap.WellFormed x.singletons x.heap
  rootLive : x.heap.live x.root = true
  ranked : x.heap.Ranked
  payloads : x.heap.JsonPayloads = true
  dictKeys : x.heap.DictKeysStr = true
  noOther : x.heap.NoOther = true

/-! ### The denotation relation -/

mutual
/-- The object graph denotes a JSON value.  `bytes` denotes a JSON string via
the decoder; `list` and `tuple` both denote arrays; `dict` denotes an object
whose member names come from each key's `.string` denotation; there is no
`.other` constructor. -/
inductive Denote (ft : FloatText) (h : Heap) : ObjId → Value → Prop where
  | null {o : ObjId} (hd : h.denotes o .none) :
      Denote ft h o .null
  | bool {o : ObjId} {b : Bool} (hd : h.denotes o (.bool b)) :
      Denote ft h o (.bool b)
  | int {o : ObjId} {n : PyLong} (hd : h.denotes o (.int n)) :
      Denote ft h o (.number n.lexeme)
  | float {o : ObjId} {f : Float} (hd : h.denotes o (.float f)) :
      Denote ft h o (.number (ft.render f))
  | str {o : ObjId} {s : PyStr} (hd : h.denotes o (.str s)) :
      Denote ft h o (.string s.codePoints)
  | bytes {o : ObjId} {b : Bytes} {cs : List Nat}
      (hd : h.denotes o (.bytes b)) (hdec : PyJson.utf8Decode b = some cs) :
      Denote ft h o (.string cs)
  | list {o : ObjId} {items : List ObjId} {vs : List Value}
      (hd : h.denotes o (.list items)) (hl : DenoteList ft h items vs) :
      Denote ft h o (.array vs)
  | tuple {o : ObjId} {items : List ObjId} {vs : List Value}
      (hd : h.denotes o (.tuple items)) (hl : DenoteList ft h items vs) :
      Denote ft h o (.array vs)
  | dict {o : ObjId} {es : List (ObjId × ObjId)} {ms : List (List Nat × Value)}
      (hd : h.denotes o (.dict es)) (hm : DenoteMembers ft h es ms) :
      Denote ft h o (.object ms)

inductive DenoteList (ft : FloatText) (h : Heap) : List ObjId → List Value → Prop where
  | nil : DenoteList ft h [] []
  | cons {i : ObjId} {is : List ObjId} {v : Value} {vs : List Value}
      (hd : Denote ft h i v) (hr : DenoteList ft h is vs) :
      DenoteList ft h (i :: is) (v :: vs)

inductive DenoteMembers (ft : FloatText) (h : Heap) :
    List (ObjId × ObjId) → List (List Nat × Value) → Prop where
  | nil : DenoteMembers ft h [] []
  | cons {k v : ObjId} {cs : List Nat} {val : Value}
      {es : List (ObjId × ObjId)} {ms : List (List Nat × Value)}
      (hk : Denote ft h k (.string cs)) (hv : Denote ft h v val)
      (hr : DenoteMembers ft h es ms) :
      DenoteMembers ft h ((k, v) :: es) ((cs, val) :: ms)
end

/-! ### Determinism -/

mutual
/-- One id denotes at most one value. -/
theorem Denote.deterministic {ft : FloatText} {h : Heap} {o : ObjId} {v v' : Value}
    (h₁ : Denote ft h o v) (h₂ : Denote ft h o v') : v = v' := by
  cases h₁ with
  | null hd =>
      cases h₂ with
      | null _ => rfl
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | bool hd =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' =>
          cases Heap.denotes_functional hd hd'
          rfl
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | int hd =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' =>
          cases Heap.denotes_functional hd hd'
          rfl
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | float hd =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' =>
          cases Heap.denotes_functional hd hd'
          rfl
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | str hd =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' =>
          cases Heap.denotes_functional hd hd'
          rfl
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | bytes hd hdec =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' hdec' =>
          cases Heap.denotes_functional hd hd'
          rw [PyJson.utf8Decode_deterministic hdec hdec']
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | list hd hl =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' hl' =>
          cases Heap.denotes_functional hd hd'
          rw [DenoteList.deterministic hl hl']
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | tuple hd hl =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' hl' =>
          cases Heap.denotes_functional hd hd'
          rw [DenoteList.deterministic hl hl']
      | dict hd' _ => cases Heap.denotes_functional hd hd'
  | dict hd hm =>
      cases h₂ with
      | null hd' => cases Heap.denotes_functional hd hd'
      | bool hd' => cases Heap.denotes_functional hd hd'
      | int hd' => cases Heap.denotes_functional hd hd'
      | float hd' => cases Heap.denotes_functional hd hd'
      | str hd' => cases Heap.denotes_functional hd hd'
      | bytes hd' _ => cases Heap.denotes_functional hd hd'
      | list hd' _ => cases Heap.denotes_functional hd hd'
      | tuple hd' _ => cases Heap.denotes_functional hd hd'
      | dict hd' hm' =>
          cases Heap.denotes_functional hd hd'
          rw [DenoteMembers.deterministic hm hm']

theorem DenoteList.deterministic {ft : FloatText} {h : Heap} {is : List ObjId}
    {vs vs' : List Value} (h₁ : DenoteList ft h is vs) (h₂ : DenoteList ft h is vs') :
    vs = vs' := by
  cases h₁ with
  | nil => cases h₂; rfl
  | cons hd hr =>
      cases h₂ with
      | cons hd' hr' => rw [Denote.deterministic hd hd', DenoteList.deterministic hr hr']

theorem DenoteMembers.deterministic {ft : FloatText} {h : Heap}
    {es : List (ObjId × ObjId)} {ms ms' : List (List Nat × Value)}
    (h₁ : DenoteMembers ft h es ms) (h₂ : DenoteMembers ft h es ms') : ms = ms' := by
  cases h₁ with
  | nil => cases h₂; rfl
  | cons hk hv hr =>
      cases h₂ with
      | cons hk' hv' hr' =>
          cases Denote.deterministic hk hk'
          rw [Denote.deterministic hv hv', DenoteMembers.deterministic hr hr']
end

/-! ### Encodability and round trip -/

/-- "The graph is supported and denotes this value". -/
structure Encodable (ft : FloatText) (x : PyJson) (v : Value) : Prop where
  graphOk : x.GraphOk
  denotes : Denote ft x.heap x.root v

/-- Denotation determinism lifted to the advertised predicate. -/
theorem Encodable.deterministic {ft : FloatText} {x : PyJson} {v v' : Value}
    (h₁ : Encodable ft x v) (h₂ : Encodable ft x v') : v = v' :=
  Denote.deterministic h₁.denotes h₂.denotes

mutual
/-- The graph-to-value bridge: each `Denote` case consumes exactly one graph
invariant. -/
theorem Denote.encodable {ft : FloatText} {x : PyJson} (g : x.GraphOk)
    {o : ObjId} {v : Value} (hd : Denote ft x.heap o v) :
    Zjson.JsonCodec.Encodable v := by
  cases hd with
  | null _ => trivial
  | bool _ => trivial
  | int hd => exact PyLong.lexeme_rfcNumber _
  | float hd =>
      obtain ⟨e, hl, he⟩ := hd
      have hb : e.obj.jsonPayloadB = true := Heap.jsonPayload_of_lookup g.payloads hl
      rw [he] at hb
      exact ft.rfc _ hb
  | str hd =>
      obtain ⟨e, hl, he⟩ := hd
      have hb : e.obj.jsonPayloadB = true := Heap.jsonPayload_of_lookup g.payloads hl
      rw [he] at hb
      exact PyStr.charsAllowed_codePoints hb
  | bytes hd hdec =>
      obtain ⟨e, hl, he⟩ := hd
      have hb : e.obj.jsonPayloadB = true := Heap.jsonPayload_of_lookup g.payloads hl
      rw [he] at hb
      exact PyJson.bytesCharsAllowed_decode hb hdec
  | list _ hl => exact DenoteList.encodable g hl
  | tuple _ hl => exact DenoteList.encodable g hl
  | dict _ hm => exact DenoteMembers.encodable g hm

theorem DenoteList.encodable {ft : FloatText} {x : PyJson} (g : x.GraphOk)
    {is : List ObjId} {vs : List Value} (hd : DenoteList ft x.heap is vs) :
    Zjson.JsonCodec.elemsEncodable vs := by
  cases hd with
  | nil => trivial
  | cons hd hr => exact ⟨Denote.encodable g hd, DenoteList.encodable g hr⟩

theorem DenoteMembers.encodable {ft : FloatText} {x : PyJson} (g : x.GraphOk)
    {es : List (ObjId × ObjId)} {ms : List (List Nat × Value)}
    (hd : DenoteMembers ft x.heap es ms) : Zjson.JsonCodec.membersEncodable ms := by
  cases hd with
  | nil => trivial
  | cons hk hv hr =>
      exact ⟨Denote.encodable g hk, Denote.encodable g hv, DenoteMembers.encodable g hr⟩
end

/-- The advertised elimination form. -/
theorem Encodable.encodable {ft : FloatText} {x : PyJson} {v : Value}
    (h : Encodable ft x v) : Zjson.JsonCodec.Encodable v :=
  Denote.encodable h.graphOk h.denotes

/-- The round-trip consequence: re-encoding the denoted value and decoding it
returns the same value. -/
theorem Encodable.decode_encode {ft : FloatText} {x : PyJson} {v : Value}
    (h : Encodable ft x v) :
    Zjson.JsonCodec.decode (Zjson.JsonCodec.encode v) = some v :=
  Zjson.JsonCodec.decode_encode v h.encodable

/-! ### Decodability bundle -/

/-- The object graph a decoder could have produced: encodable, with a
codec-encodable value, and with no cell outside the root's reach.  The
`valueEncodable` field is propositionally implied by `encodable` and is kept so
a consumer can use it without the proof. -/
structure Decodable (ft : FloatText) (v : Value) (x : PyJson) : Prop where
  encodable : Encodable ft x v
  valueEncodable : Zjson.JsonCodec.Encodable v
  compact : x.heap.Compact x.root

/-- The only constructor of `Decodable`, making the redundant field's
provenance explicit. -/
theorem Decodable.ofEncodable {ft : FloatText} {v : Value} {x : PyJson}
    (h : Encodable ft x v) (hc : x.heap.Compact x.root) : Decodable ft v x :=
  { encodable := h, valueEncodable := h.encodable, compact := hc }

/-- Reachability elimination without unfolding the structure. -/
theorem Decodable.reaches {ft : FloatText} {v : Value} {x : PyJson}
    (h : Decodable ft v x) {e : ObjId × HeapObject} (he : e ∈ x.heap) :
    x.heap.Reaches x.root e.1 :=
  h.compact e he

end Zjson.CPython
