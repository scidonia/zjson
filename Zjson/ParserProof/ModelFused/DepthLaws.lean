/-
# The depth boundary

`depth_boundary`: the fused parser accepts a bracket tower of `d + 1` nested
empty arrays exactly while that nesting fits `maxDepth`, and refuses the first
tower whose nesting does not.

The document is `nestedDoc d`, `d + 1` opens followed by `d + 1` closes; the
value is `nestedArray d`.  The tower is read through one family of lemmas, so
the value recursion's descent is the same computation for the accepted and the
refused towers: it walks `n` opens and reports `.depth` at the level where the
depth counter first reaches `maxDepth`.

Acceptance is the completeness contract at the tower's strict derivation; the
refusal is the value recursion itself, which the document verdict resolves to
`.depthExceeded`.
-/
import Zjson.ParserProof.ModelFused.Entry
import Zjson.ParserProof.ModelFused.CoreContracts

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON
open ByteString

/-! ## The bracket tower -/

/-- `o` opening brackets followed by `c` closing brackets, built one byte at a
time so that its lookups and drops reduce without list arithmetic. -/
def tower : Nat → Nat → Bytes
  | 0, c => ByteString.literal (List.replicate c 0x5D)
  | Nat.succ o, c => (0x5B : UInt8) +: tower o c

theorem tower_zero (c : Nat) :
    tower 0 c = ByteString.literal (List.replicate c 0x5D) := rfl

theorem tower_succ (o c : Nat) :
    tower (Nat.succ o) c = (0x5B : UInt8) +: tower o c := rfl

theorem isSpaceB_open : IsSpaceB (0x5B : UInt8) = false := by decide +kernel

theorem isSpaceB_close : IsSpaceB (0x5D : UInt8) = false := by decide +kernel

/-- The literal spelling of the tower: `o` opens, then `c` closes. -/
theorem literal_tower (o c : Nat) :
    ByteString.literal (List.replicate o (0x5B : UInt8) ++
      List.replicate c (0x5D : UInt8)) = tower o c := by
  induction o with
  | zero => rfl
  | succ o ih =>
      change ByteString.literal (((0x5B : UInt8) :: List.replicate o 0x5B) ++
        List.replicate c 0x5D) = tower (Nat.succ o) c
      rw [List.cons_append, ByteString.literal_cons, ih, tower_succ]

/-- `nestedDoc` is the tower with equally many opens and closes. -/
theorem nestedDoc_eq_tower (d : Nat) : nestedDoc d = tower (d + 1) (d + 1) := by
  unfold nestedDoc
  exact literal_tower (d + 1) (d + 1)

theorem tower_len (o c : Nat) : (tower o c).length = o + c := by
  induction o with
  | zero =>
      rw [tower_zero, ByteString.length_eq_size, ByteString.size_literal,
        List.length_replicate]
      omega
  | succ o ih =>
      rw [tower_succ, ByteString.length_cons, ih]
      omega

/-! ## The tower's bytes and drops -/

/-- The `Nat.succ` spelling of `ByteString.getElem?_cons_succ`. -/
theorem getElem?_cons_succ' (b : UInt8) (bs : Bytes) (i : Nat) :
    (b +: bs)[Nat.succ i]? = bs[i]? :=
  ByteString.getElem?_cons_succ b bs i

/-- The `Nat.succ` spelling of `ByteString.drop_succ_cons`. -/
theorem drop_succ_cons' (b : UInt8) (bs : Bytes) (i : Nat) :
    ByteString.drop (b +: bs) (Nat.succ i) = ByteString.drop bs i :=
  ByteString.drop_succ_cons b bs i

/-- An opening bracket's position. -/
theorem tower_get_open (o i c : Nat) (h : i < o) :
    (tower o c)[i]? = some (0x5B : UInt8) := by
  induction o generalizing i with
  | zero => omega
  | succ o ih =>
      cases i with
      | zero => rw [tower_succ, ByteString.getElem?_cons_zero]
      | succ i =>
          rw [tower_succ, getElem?_cons_succ']
          exact ih i (by omega)

/-- A closing bracket's position: `m` closes into the close run. -/
theorem tower_get_close (o m c : Nat) (h : m < c) :
    (tower o c)[o + m]? = some (0x5D : UInt8) := by
  induction o with
  | zero =>
      rw [tower_zero, ByteString.getElem?_literal]
      exact List.getElem?_eq_some_iff.mpr ⟨by simpa using h, by simp⟩
  | succ o ih =>
      rw [show Nat.succ o + m = Nat.succ (o + m) by omega, tower_succ,
        getElem?_cons_succ']
      exact ih

/-- Dropping `j` bytes of a tower leaves the tower with `o - j` opens. -/
theorem tower_drop (o c j : Nat) (h : j ≤ o) :
    ByteString.drop (tower o c) j = tower (o - j) c := by
  induction o generalizing j with
  | zero =>
      have hj : j = 0 := by omega
      subst hj
      rw [ByteString.drop_zero, Nat.sub_zero]
  | succ o ih =>
      cases j with
      | zero => rw [ByteString.drop_zero, Nat.sub_zero]
      | succ j =>
          rw [tower_succ, drop_succ_cons', ih j (by omega),
            show Nat.succ o - Nat.succ j = o - j by omega]

/-- A tower's first byte is never whitespace, and neither is any later one. -/
theorem spaceRun_tower (o c : Nat) : spaceRun (tower o c) = 0 := by
  induction o with
  | zero =>
      rw [tower_zero]
      cases c with
      | zero => exact spaceRun_empty
      | succ c =>
          change spaceRun ((0x5D : UInt8) +: ByteString.literal
            (List.replicate c 0x5D)) = 0
          rw [spaceRun_cons, isSpaceB_close]
          simp
  | succ o _ =>
      rw [tower_succ, spaceRun_cons, isSpaceB_open]
      simp

/-- The close run on its own has no leading whitespace either. -/
theorem spaceRun_drop_tower_zero (c i : Nat) :
    spaceRun (ByteString.drop (tower 0 c) i) = 0 := by
  induction c generalizing i with
  | zero =>
      cases i with
      | zero => show spaceRun ByteString.empty = 0; exact spaceRun_empty
      | succ i => show spaceRun ByteString.empty = 0; exact spaceRun_empty
  | succ c ih =>
      have ht : tower 0 (Nat.succ c) = (0x5D : UInt8) +: tower 0 c := rfl
      rw [ht]
      cases i with
      | zero =>
          rw [ByteString.drop_zero, spaceRun_cons, isSpaceB_close]
          simp
      | succ i => rw [drop_succ_cons', ih i]

theorem spaceRun_drop_tower (o c i : Nat) :
    spaceRun (ByteString.drop (tower o c) i) = 0 := by
  induction o generalizing i with
  | zero => exact spaceRun_drop_tower_zero c i
  | succ o ih =>
      rw [tower_succ]
      cases i with
      | zero =>
          rw [ByteString.drop_zero, spaceRun_cons, isSpaceB_open]
          simp
      | succ i => rw [drop_succ_cons', ih i]

/-- The whitespace skip on a tower is the identity: every byte it could read is
a bracket. -/
theorem skipFrom_tower (o c i : Nat) : skipFrom (tower o c) i = i := by
  rw [skipFrom_def, spaceRun_drop_tower]
  omega

/-- Every byte of a tower is ASCII. -/
theorem tower_byte_lt (o c j : Nat) {b : UInt8} (h : (tower o c)[j]? = some b) :
    b < 0x80 := by
  induction o generalizing j with
  | zero =>
      rw [tower_zero, ByteString.getElem?_literal] at h
      obtain ⟨_, hb⟩ := List.getElem?_eq_some_iff.mp h
      have hb' : b = 0x5D := by rw [← hb]; simp
      rw [hb']
      decide +kernel
  | succ o ih =>
      cases j with
      | zero =>
          rw [tower_succ, ByteString.getElem?_cons_zero] at h
          have hb : b = 0x5B := (Option.some.inj h).symm
          rw [hb]
          decide +kernel
      | succ j =>
          rw [tower_succ, getElem?_cons_succ'] at h
          exact ih j h

/-! ## The tower's depth and strict text -/

theorem depth_nestedArray (d : Nat) : Value.depth (nestedArray d) = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
      show Value.depth (Value.array [nestedArray d]) = Nat.succ d + 1
      simp only [Value.depth, elemsDepth, ih, Nat.max_zero]
      omega

/-- Strict UTF-8 is automatic on ASCII input: every step consumes its own byte.
-/
theorem strictUtf8From_ascii (bs : Bytes) (i fuel : Nat)
    (hall : ∀ (j : Nat) (b : UInt8), i ≤ j → j < bs.length →
      bs[j]? = some b → b < 0x80)
    (hf : bs.length ≤ i + fuel) : strictUtf8From bs i fuel = true := by
  induction fuel generalizing i with
  | zero =>
      have hi : bs.length ≤ i := by omega
      show decide (i ≥ bs.length) = true
      rw [decide_eq_true_eq]
      simpa [ByteString.length] using hi
  | succ fuel ih =>
      show (if i ≥ bs.length then true
            else
              match utf8Step bs i bs.length with
              | some (_, k) => strictUtf8From bs (i + k) fuel
              | none => false) = true
      by_cases hi : i < bs.length
      · have hget : bs[i]? = some bs[i] := ByteString.getElem?_eq_getElem hi
        have h80 : bs[i] < 0x80 := hall i bs[i] (Nat.le_refl i) hi hget
        have hstep : utf8Step bs i bs.length = some (bs[i].toNat, 1) := by
          unfold utf8Step
          rw [dif_pos hi, hget]
          simp only
          rw [if_pos h80]
        rw [if_neg (by omega : ¬ i ≥ bs.length), hstep]
        simp only
        exact ih (i + 1) (fun j b hij hjb hbj => hall j b (by omega) hjb hbj)
          (by omega)
      · rw [if_pos (by omega : i ≥ bs.length)]

theorem strictUtf8_tower (o c : Nat) : strictUtf8 (tower o c) = true := by
  unfold strictUtf8
  exact strictUtf8From_ascii (tower o c) 0 (tower o c).length
    (fun j b _ hjb hbj => tower_byte_lt o c j hbj) (by omega)

/-- The strict derivation of the tower's value: `n` nested opens at index `j`,
with at least `n` closes available. -/
theorem valueAt_tower (j n c : Nat) (hn : 1 ≤ n) (hc : n ≤ c) :
    ValueAt .strict (tower (j + n) c) j (nestedArray (n - 1)) (j + 2 * n) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero =>
          show ValueAt .strict (tower (j + 1) c) j (.array []) (j + 1 + 1)
          refine ValueAt.array (i := j) (k := j + 1) (vs := []) ?_ ?_ ?_
          · exact tower_get_open (j + 1) j c (by omega)
          · rw [skipFrom_tower]
            exact ArrBody.empty (tower_get_close (j + 1) 0 c (by omega))
          · exact tower_get_close (j + 1) 0 c (by omega)
      | succ m =>
          have hchild := ih (j + 1) (by omega) (by omega)
          rw [show j + Nat.succ (Nat.succ m) = (j + 1) + (m + 1) by omega]
          rw [show j + 2 * Nat.succ (Nat.succ m) = (j + 1) + 2 * (m + 1) + 1
            by omega]
          refine ValueAt.array (i := j) (k := (j + 1) + 2 * (m + 1))
            (vs := [nestedArray m]) ?_ ?_ ?_
          · exact tower_get_open ((j + 1) + (m + 1)) j c (by omega)
          · rw [skipFrom_tower]
            refine ArrBody.elems (Elems.last hchild ?_) ?_
            · refine ⟨Nat.le_refl _, ?_⟩
              intro k b h1 h2 _
              omega
            · have hcl := tower_get_close ((j + 1) + (m + 1)) (m + 1) c (by omega)
              rw [show ((j + 1) + (m + 1)) + (m + 1) = (j + 1) + 2 * (m + 1)
                by omega] at hcl
              exact hcl
          · have hcl := tower_get_close ((j + 1) + (m + 1)) (m + 1) c (by omega)
            rw [show ((j + 1) + (m + 1)) + (m + 1) = (j + 1) + 2 * (m + 1)
              by omega] at hcl
            exact hcl

/-- The tower's value is a strict text of the tower's document. -/
theorem strictText_nestedDoc (d : Nat) : StrictText (nestedDoc d) (nestedArray d) := by
  rw [nestedDoc_eq_tower]
  refine ⟨0, 0 + 2 * (d + 1), ?_, ?_, ?_⟩
  · exact skipFrom_tower (d + 1) (d + 1) 0
  · have hval := valueAt_tower 0 (d + 1) (d + 1) (by omega) (by omega)
    rw [show 0 + (d + 1) = d + 1 by omega] at hval
    rw [show d + 1 - 1 = d by omega] at hval
    exact hval
  · rw [show 0 + 2 * (d + 1) = (d + 1) + (d + 1) by omega, skipFrom_tower,
      tower_len]

/-! ## The value recursion's equations

The two equations the reductions below use, with the `Nat.succ` fuel shape an
induction on the fuel counter produces. -/

/-- The whitespace skip never moves back. -/
theorem le_skipFrom (bs : Bytes) (i : Nat) : i ≤ skipFrom bs i := by
  unfold skipFrom
  omega

/-- A value at `i` ends strictly inside the skip from `i + 1`. -/
theorem lt_skipFrom_succ (bs : Bytes) (i : Nat) : i < skipFrom bs (i + 1) + 1 := by
  unfold skipFrom
  omega

/-- The skip from `i + 1` is past `i`. -/
theorem lt_skipFrom_succ_index (bs : Bytes) (i : Nat) : i < skipFrom bs (i + 1) := by
  unfold skipFrom
  omega

/-- A value at `i` whose tail starts at `i + 1` ends before the tail's skip. -/
theorem lt_of_skipFrom_lt (bs : Bytes) {i nxt : Nat} (h : skipFrom bs (i + 1) ≤ nxt) :
    i < nxt := by
  have h1 := lt_skipFrom_succ_index bs i
  omega

/-- A value at `i` that ends at `nxt` ends no later than the skip from `nxt`. -/
theorem le_skipFrom_succ_of_lt (bs : Bytes) {i nxt : Nat} (h : i < nxt) :
    i ≤ skipFrom bs nxt + 1 := by
  have h1 := le_skipFrom bs nxt
  omega

/-- A value at `i` that ends at `nxt` ends strictly inside the skip from the
skip that follows `nxt`. -/
theorem lt_skipFrom_skipFrom (bs : Bytes) {i nxt : Nat} (h : i < nxt) :
    i < skipFrom bs (skipFrom bs nxt + 1) := by
  have h1 := le_skipFrom bs nxt
  have h2 := le_skipFrom bs (skipFrom bs nxt + 1)
  omega

/-- A `[` scrutinee does not take the `]` branch, so the value recursion always
continues into the element tail. -/
theorem step_open_ne_close {α : Type} (D M : α) :
    (match (some (0x5B : UInt8) : Option UInt8) with
      | some 0x5D => D
      | _ => M) = M := by
  split
  · rename_i h
    exact absurd (Option.some.inj h) (by decide +kernel)
  · rfl

theorem parseValue_succ (bs : Bytes) (i depth f : Nat) :
    parseValue bs i depth (Nat.succ f) =
      (match bs[i]? with
      | none => .bad ⟨.unexpectedByte, i⟩
      | some 0x7B =>
          if depth ≥ maxDepth then .depth i
          else
            match bs[skipFrom bs (i + 1)]? with
            | some 0x7D =>
                .done ⟨.object [], skipFrom bs (i + 1) + 1,
                  lt_skipFrom_succ bs i⟩
            | _ =>
                match parseMembersTail bs (skipFrom bs (i + 1)) (depth + 1) f with
                | .done t =>
                    .done ⟨.object t.members, t.next, lt_of_skipFrom_lt bs t.moved⟩
                | .bad r => .bad r
                | .depth o => .depth o
                | .exhausted => .exhausted
      | some 0x5B =>
          if depth ≥ maxDepth then .depth i
          else
            match bs[skipFrom bs (i + 1)]? with
            | some 0x5D =>
                .done ⟨.array [], skipFrom bs (i + 1) + 1,
                  lt_skipFrom_succ bs i⟩
            | _ =>
                match parseElemsTail bs (skipFrom bs (i + 1)) (depth + 1) f with
                | .done t =>
                    .done ⟨.array t.values, t.next, lt_of_skipFrom_lt bs t.moved⟩
                | .bad r => .bad r
                | .depth o => .depth o
                | .exhausted => .exhausted
      | some 0x22 => stringAt bs i
      | some 0x2D => numberAt bs i
      | some b =>
          if isDigit b then numberAt bs i
          else if (b = 0x74 ∨ b = 0x66 ∨ b = 0x6E) then literalAt bs i
          else .bad ⟨.unexpectedByte, i⟩) := by
  rw [parseValue.eq_def]
  rfl

theorem parseElemsTail_succ (bs : Bytes) (i depth f : Nat) :
    parseElemsTail bs i depth (Nat.succ f) =
      (match parseValue bs i depth f with
      | .done p =>
          match bs[skipFrom bs p.next]? with
          | some 0x5D =>
              .done ⟨[p.value], skipFrom bs p.next + 1,
                le_skipFrom_succ_of_lt bs p.consumed⟩
          | some 0x2C =>
              match parseElemsTail bs (skipFrom bs (skipFrom bs p.next + 1))
                  depth f with
              | .done t =>
                  .done ⟨p.value :: t.values, t.next,
                    Nat.le_of_lt (Nat.lt_of_lt_of_le
                      (lt_skipFrom_skipFrom bs p.consumed) t.moved)⟩
              | .bad r => .bad r
              | .depth o => .depth o
              | .exhausted => .exhausted
          | _ => .bad ⟨.expectedComma, skipFrom bs p.next⟩
      | .bad r => .bad r
      | .depth o => .depth o
      | .exhausted => .exhausted) := by
  rw [parseElemsTail.eq_def]
  rfl

/-- Two parsed values with the same value and cursor are equal; the progress
proof is a proposition. -/
theorem parsed_ext {src : Nat} {a b : Parsed src}
    (hv : a.value = b.value) (hn : a.next = b.next) : a = b := by
  obtain ⟨va, na, pa⟩ := a
  obtain ⟨vb, nb, pb⟩ := b
  simp only at hv hn
  subst hv
  subst hn
  exact congrArg (fun p => (⟨va, na, p⟩ : Parsed src)) (Subsingleton.elim pa pb)

/-- The value recursion on an accepted tower: `m + 1` opens at index `j` are a
`.done` of `m` nested arrays, ending after all of them. -/
theorem parseValue_tower_done (m j c k fuel : Nat) (hc : m + 1 ≤ c)
    (hf : 2 * (m + 1) ≤ fuel) (hk : k + m + 1 ≤ maxDepth) :
    ∃ p : Parsed j, parseValue (tower (j + (m + 1)) c) j k fuel = .done p ∧
      p.value = nestedArray m ∧ p.next = j + 2 * (m + 1) := by
  induction m generalizing j k fuel with
  | zero =>
      cases fuel with
      | zero => exfalso; omega
      | succ F =>
          rw [show j + (0 + 1) = j + 1 by omega]
          have hbyte : (tower (j + 1) c)[j]? = some (0x5B : UInt8) :=
            tower_get_open (j + 1) j c (by omega)
          have hlook : (tower (j + 1) c)[skipFrom (tower (j + 1) c) (j + 1)]? =
              some (0x5D : UInt8) := by
            rw [skipFrom_tower]
            exact tower_get_close (j + 1) 0 c (by omega)
          refine ⟨⟨nestedArray 0, j + 2 * (0 + 1), by omega⟩, ?_, rfl, rfl⟩
          rw [parseValue_succ, hbyte]
          simp only
          rw [if_neg (by omega : ¬ maxDepth ≤ k)]
          rw [hlook]
          simp only
          have hnext : skipFrom (tower (j + 1) c) (j + 1) + 1 =
              j + 2 * (0 + 1) := by
            rw [skipFrom_tower]
          exact congrArg Step.done (parsed_ext rfl hnext)
  | succ m ih =>
      cases fuel with
      | zero => exfalso; omega
      | succ F =>
          cases F with
          | zero => exfalso; omega
          | succ F' =>
              have hbs : tower (skipFrom (tower (j + (Nat.succ m + 1)) c) (j + 1) +
                  (m + 1)) c = tower (j + (Nat.succ m + 1)) c := by
                rw [skipFrom_tower]
                congr 1
                omega
              obtain ⟨p, hstep, hv, hn⟩ :=
                ih (skipFrom (tower (j + (Nat.succ m + 1)) c) (j + 1)) (k + 1) F'
                  (by omega) (by omega) (by omega)
              rw [hbs] at hstep
              have hbyte : (tower (j + (Nat.succ m + 1)) c)[j]? = some (0x5B : UInt8) :=
                tower_get_open (j + (Nat.succ m + 1)) j c (by omega)
              have hlook1 :
                  (tower (j + (Nat.succ m + 1)) c)[skipFrom
                    (tower (j + (Nat.succ m + 1)) c) (j + 1)]? =
                    some (0x5B : UInt8) := by
                rw [skipFrom_tower]
                exact tower_get_open (j + (Nat.succ m + 1)) (j + 1) c (by omega)
              have hlook2 :
                  (tower (j + (Nat.succ m + 1)) c)[skipFrom
                    (tower (j + (Nat.succ m + 1)) c) p.next]? =
                    some (0x5D : UInt8) := by
                rw [hn, skipFrom_tower, skipFrom_tower]
                have hcl := tower_get_close (j + (Nat.succ m + 1)) (m + 1) c (by omega)
                rw [show j + (Nat.succ m + 1) + (m + 1) = j + 1 + 2 * (m + 1)
                  by omega] at hcl
                exact hcl
              refine ⟨⟨nestedArray (Nat.succ m), j + 2 * (Nat.succ m + 1), by omega⟩,
                ?_, rfl, rfl⟩
              rw [parseValue_succ, hbyte]
              simp only
              rw [if_neg (by omega : ¬ maxDepth ≤ k)]
              rw [hlook1, step_open_ne_close]
              rw [parseElemsTail_succ, hstep]
              simp only
              rw [hlook2]
              simp only
              have hnext : skipFrom (tower (j + (Nat.succ m + 1)) c) p.next + 1 =
                  j + 2 * (Nat.succ m + 1) := by
                rw [hn, skipFrom_tower, skipFrom_tower]
                omega
              exact congrArg Step.done (parsed_ext (by rw [hv]; rfl) hnext)

/-- The value recursion on a refused tower: `m + 1` opens at index `j` descend to
the level whose depth counter first reaches `maxDepth`, and the refusal is the
position of that level's open. -/
theorem parseValue_tower_depth (m j c k fuel : Nat) (hc : m + 1 ≤ c)
    (hf : 2 * (m + 1) ≤ fuel) (hk : maxDepth < k + m + 1) :
    parseValue (tower (j + (m + 1)) c) j k fuel = .depth (j + (maxDepth - k)) := by
  induction m generalizing j k fuel with
  | zero =>
      cases fuel with
      | zero => exfalso; omega
      | succ F =>
          rw [show j + (0 + 1) = j + 1 by omega]
          rw [parseValue_succ, tower_get_open (j + 1) j c (by omega)]
          simp only
          rw [if_pos (by omega : maxDepth ≤ k)]
          rw [show maxDepth - k = 0 by omega, Nat.add_zero]
  | succ m ih =>
      cases fuel with
      | zero => exfalso; omega
      | succ F =>
          cases F with
          | zero => exfalso; omega
          | succ F' =>
              have hbs : tower (skipFrom (tower (j + (Nat.succ m + 1)) c) (j + 1) +
                  (m + 1)) c = tower (j + (Nat.succ m + 1)) c := by
                rw [skipFrom_tower]
                congr 1
                omega
              have hstep := ih (skipFrom (tower (j + (Nat.succ m + 1)) c) (j + 1))
                (k + 1) F' (by omega) (by omega) (by omega)
              rw [hbs] at hstep
              rw [parseValue_succ,
                tower_get_open (j + (Nat.succ m + 1)) j c (by omega)]
              simp only
              by_cases hkm : maxDepth ≤ k
              · rw [if_pos hkm]
                rw [show maxDepth - k = 0 by omega, Nat.add_zero]
              · rw [if_neg hkm]
                have hlook : (tower (j + (Nat.succ m + 1)) c)[skipFrom
                    (tower (j + (Nat.succ m + 1)) c) (j + 1)]? =
                    some (0x5B : UInt8) := by
                  rw [skipFrom_tower]
                  exact tower_get_open (j + (Nat.succ m + 1)) (j + 1) c (by omega)
                rw [hlook, step_open_ne_close]
                rw [parseElemsTail_succ, hstep]
                simp only
                rw [show skipFrom (tower (j + (Nat.succ m + 1)) c) (j + 1) +
                    (maxDepth - (k + 1)) = j + (maxDepth - k) by
                  rw [skipFrom_tower]
                  omega]

/-! ## The document verdict on the tower -/

/-- A tower whose nesting does not fit is refused at the limit. -/
theorem fusedParse_nestedDoc_depth (d : Nat) (h : maxDepth < d + 1) :
    fusedParse (nestedDoc d) = .depthExceeded maxDepth := by
  rw [nestedDoc_eq_tower]
  show fusedParseWith (tower (d + 1) (d + 1))
    (docFuel (tower (d + 1) (d + 1))) = .depthExceeded maxDepth
  have hfuel : docFuel (tower (d + 1) (d + 1)) =
      2 * (tower (d + 1) (d + 1)).length + 2 := rfl
  unfold fusedParseWith
  simp only
  rw [skipFrom_tower]
  have hparse := parseValue_tower_depth d 0 (d + 1) 0
    (docFuel (tower (d + 1) (d + 1))) (by omega) (by rw [hfuel, tower_len]; omega)
    (by omega)
  rw [show 0 + (d + 1) = d + 1 by omega] at hparse
  rw [show 0 + (maxDepth - 0) = maxDepth by omega] at hparse
  rw [hparse]
  simp only
  unfold resolveDepth
  rw [strictUtf8_tower]
  simp

/-- A tower whose nesting fits is accepted. -/
theorem fusedParse_nestedDoc_ok_of (hc : FusedComplete) (d : Nat)
    (h : d + 1 ≤ maxDepth) :
    fusedParse (nestedDoc d) = .ok (nestedArray d) :=
  hc (nestedDoc d) (nestedArray d) (strictText_nestedDoc d)
    (by rw [depth_nestedArray]; omega)

/-- The depth boundary: the tower of `d + 1` nested arrays is accepted exactly
while it fits `maxDepth`, and refused at the limit otherwise. -/
theorem depth_boundary_of (hc : FusedComplete) : depth_boundary :=
  ⟨fun d h => fusedParse_nestedDoc_ok_of hc d h,
   fun d h => fusedParse_nestedDoc_depth d h⟩

/-! ## Concrete instances -/

theorem depth_boundary_0 : fusedParse (nestedDoc 0) = .ok (nestedArray 0) := by
  decide +kernel

theorem depth_boundary_1 : fusedParse (nestedDoc 1) = .ok (nestedArray 1) := by
  decide +kernel

theorem depth_boundary_2 : fusedParse (nestedDoc 2) = .ok (nestedArray 2) := by
  decide +kernel

theorem depth_boundary_1023_of (hc : FusedComplete) :
    fusedParse (nestedDoc 1023) = .ok (nestedArray 1023) :=
  depth_boundary_of hc |>.1 1023 (by decide)

theorem depth_boundary_1024 :
    fusedParse (nestedDoc 1024) = .depthExceeded maxDepth :=
  fusedParse_nestedDoc_depth 1024 (by decide)

theorem depth_boundary_1025 :
    fusedParse (nestedDoc 1025) = .depthExceeded maxDepth :=
  fusedParse_nestedDoc_depth 1025 (by decide)

theorem depth_boundary_1024_offset :
    (fusedParse (nestedDoc 1024)).offsetCode = 1024 := by
  rw [depth_boundary_1024]
  rfl

#print axioms depth_boundary_of
#print axioms fusedParse_nestedDoc_depth
#print axioms fusedParse_nestedDoc_ok_of
#print axioms depth_boundary_1024

end Zjson.ParserProof.ModelFused
