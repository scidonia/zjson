/-
# Soundness of the fused value recursion

The parser's value recursion against the RFC 8259 grammar of `Spec.lean`.  The
three recursive functions share one path fuel, so their soundness is one
strong-induction statement over that fuel: a successful `parseValue` is a
`ValueAt` derivation at the same span and respects the nesting limit; a
successful element or member tail is an `Elems`/`Members` derivation ending at a
closing bracket, with every child within the limit.

The leaf scans are taken as the `LiteralSound`/`NumberSound`/`StringSound`
hypotheses of `LeafContracts`; the recursion is proved conditional on them.

The document corollary reads `fusedParseWith`'s trailing-data test: when the
test is false the cursor after the value is inside or past the document's end,
and a grammar end can be moved to the document's end, so the value is a `TextAt`
and therefore a `ValidDocument`.
-/
import Zjson.ParserProof.ModelFused.LeafContracts
import Zjson.ParserProof.ModelFused.Fused

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Zjson.ParserProof.ModelFused

open LeanLLVM.JSON

/-! ## Depth arithmetic -/

/-- A bound on each element is a bound on the element list's depth. -/
theorem elemsDepth_le {vs : List Value} {b : Nat}
    (h : ∀ v ∈ vs, Value.depth v ≤ b) : elemsDepth vs ≤ b := by
  induction vs with
  | nil => simp [elemsDepth]
  | cons v vs ih =>
      have hv : Value.depth v ≤ b := h v (by simp)
      have hvs : ∀ x ∈ vs, Value.depth x ≤ b := fun x hx => h x (by simp [hx])
      have hih := ih hvs
      simp only [elemsDepth]
      omega

/-- A bound on each member's value is a bound on the member list's depth. -/
theorem membersDepth_le {ms : List (List Nat × Value)} {b : Nat}
    (h : ∀ m ∈ ms, Value.depth m.2 ≤ b) : membersDepth ms ≤ b := by
  induction ms with
  | nil => simp [membersDepth]
  | cons m ms ih =>
      have hm : Value.depth m.2 ≤ b := h m (by simp)
      have hms : ∀ x ∈ ms, Value.depth x.2 ≤ b := fun x hx => h x (by simp [hx])
      have hih := ih hms
      simp only [membersDepth]
      omega

/-! ## The three soundness statements at one fuel -/

/-- Soundness at a fixed fuel: the value recursion, the element tail and the
member tail, with the nesting limit invariant the recursion maintains.  The
`depth ≤ maxDepth` premises are the invariant: a container is entered only below
the limit, so its children are called at `depth + 1 ≤ maxDepth`. -/
def SoundAt (bs : Bytes) (fuel : Nat) : Prop :=
  (∀ (i depth : Nat), depth ≤ maxDepth → ∀ p : Parsed i,
      parseValue bs i depth fuel = .done p →
        depth + Value.depth p.value ≤ maxDepth ∧
          ValueAt .strict bs i p.value p.next) ∧
  (∀ (i childDepth : Nat), childDepth ≤ maxDepth → ∀ t : ElemsTail i,
      parseElemsTail bs i childDepth fuel = .done t →
        (∀ v ∈ t.values, childDepth + Value.depth v ≤ maxDepth) ∧
        (∃ k, Elems .strict bs i t.values k ∧
          bs[k]? = some 0x5D ∧ t.next = k + 1)) ∧
  (∀ (i childDepth : Nat), childDepth ≤ maxDepth → ∀ t : MembersTail i,
      parseMembersTail bs i childDepth fuel = .done t →
        (∀ m ∈ t.members, childDepth + Value.depth m.2 ≤ maxDepth) ∧
        (∃ k, Members .strict bs i t.members k ∧
          bs[k]? = some 0x7D ∧ t.next = k + 1))

/-- The recursion is sound at every fuel.  Strong induction: a step at `f + 1`
calls the tails at `f`, and a tail at `f + 1` calls the value recursion and
itself at `f`. -/
theorem soundAt_all (bs : Bytes) (hl : LiteralSound bs) (hn : NumberSound bs)
    (hs : StringSound bs) : ∀ fuel, SoundAt bs fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | _ fuel ih =>
    rcases fuel with _ | f
    · refine ⟨?_, ?_, ?_⟩
      · intro i depth hd p h
        simp only [parseValue] at h
        cases h
      · intro i childDepth hd t h
        simp only [parseElemsTail] at h
        cases h
      · intro i childDepth hd t h
        simp only [parseMembersTail] at h
        cases h
    · obtain ⟨ihv, ihe, ihm⟩ := ih f (by omega)
      refine ⟨?_, ?_, ?_⟩
      · -- one value at `f + 1`
        intro i depth hd p h
        simp only [parseValue] at h
        split at h
        · cases h
        · -- `{`
          rename_i hx hb
          split at h
          · cases h
          · split at h
            · -- `{}`
              rename_i hx2 hclose
              cases h
              constructor
              · simp only [Value.depth, membersDepth]
                omega
              · exact ValueAt.object hb (ObjBody.empty hclose) hclose
            · -- non-empty object
              rename_i hx2 hne
              split at h
              · rename_i t ht
                cases h
                obtain ⟨htb, k, hmem, hcl, hnext⟩ :=
                  ihm (skipFrom bs (i + 1)) (depth + 1) (by omega) t ht
                constructor
                · have hbnd : membersDepth t.members ≤ maxDepth - (depth + 1) :=
                    membersDepth_le (fun m hm => by have := htb m hm; omega)
                  simp only [Value.depth]
                  omega
                · change ValueAt .strict bs i (.object t.members) t.next
                  rw [hnext]
                  exact ValueAt.object hb (ObjBody.members hmem hcl) hcl
              all_goals cases h
        · -- `[`
          rename_i hx hb
          split at h
          · cases h
          · split at h
            · -- `[]`
              rename_i hx2 hclose
              cases h
              constructor
              · simp only [Value.depth, elemsDepth]
                omega
              · exact ValueAt.array hb (ArrBody.empty hclose) hclose
            · -- non-empty array
              rename_i hx2 hne
              split at h
              · rename_i t ht
                cases h
                obtain ⟨htb, k, helems, hcl, hnext⟩ :=
                  ihe (skipFrom bs (i + 1)) (depth + 1) (by omega) t ht
                constructor
                · have hbnd : elemsDepth t.values ≤ maxDepth - (depth + 1) :=
                    elemsDepth_le (fun x hx => by have := htb x hx; omega)
                  simp only [Value.depth]
                  omega
                · change ValueAt .strict bs i (.array t.values) t.next
                  rw [hnext]
                  exact ValueAt.array hb (ArrBody.elems helems hcl) hcl
              all_goals cases h
        · -- `"` — the string leaf
          rename_i hx hb
          obtain ⟨cs, hval, hstr⟩ := hs i p hb h
          constructor
          · rw [hval]
            simp only [Value.depth]
            omega
          · rw [hval]
            exact ValueAt.string hstr
        · -- `-` — the number leaf
          rename_i hx hb
          obtain ⟨hvat, hshape, _hstop⟩ := hn i p h
          obtain ⟨lex, hlex⟩ := hshape
          rw [hlex] at hvat ⊢
          constructor
          · simp only [Value.depth]
            omega
          · exact hvat
        · -- a digit or a literal's first byte; the fallthrough is a refusal
          rename_i hx b h1 h2 h3 h4 hb
          by_cases hdigit : isDigit b = true
          · rw [if_pos hdigit] at h
            obtain ⟨hvat, hshape, _hstop⟩ := hn i p h
            obtain ⟨lex, hlex⟩ := hshape
            rw [hlex] at hvat ⊢
            constructor
            · simp only [Value.depth]
              omega
            · exact hvat
          · rw [if_neg hdigit] at h
            by_cases hlit : (b = 0x74 ∨ b = 0x66 ∨ b = 0x6E)
            · rw [if_pos hlit] at h
              obtain ⟨hvat, hshape, _hstop⟩ := hl i p h
              constructor
              · rcases hshape with h1 | h1 | h1 <;>
                  (rw [h1]; simp only [Value.depth]; omega)
              · exact hvat
            · rw [if_neg hlit] at h
              cases h
      · -- one element tail at `f + 1`
        intro i childDepth hd t h
        simp only [parseElemsTail] at h
        split at h
        · -- the value succeeded
          rename_i p hp
          split at h
          · -- `]`
            rename_i hx hclose
            cases h
            obtain ⟨hvb, hvat⟩ := ihv i childDepth hd p hp
            constructor
            · intro x hx
              rcases List.mem_singleton.mp hx with rfl
              exact hvb
            · refine ⟨skipFrom bs p.next,
                Elems.last hvat (skipFrom_space bs p.next), hclose, rfl⟩
          · -- `,`
            rename_i hx hcomma
            split at h
            · rename_i t' ht'
              cases h
              obtain ⟨hvb, hvat⟩ := ihv i childDepth hd p hp
              obtain ⟨htb, k, helems, hcl, hnext⟩ :=
                ihe (skipFrom bs (skipFrom bs p.next + 1)) childDepth hd t' ht'
              constructor
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hvb
                · exact htb x hx
              · refine ⟨k, ?_, hcl, hnext⟩
                exact Elems.cons hvat (skipFrom_space bs p.next) hcomma
                  (skipFrom_space bs (skipFrom bs p.next + 1)) helems
            all_goals cases h
          all_goals cases h
        all_goals cases h
      · -- one member tail at `f + 1`
        intro i childDepth hd t h
        simp only [parseMembersTail] at h
        split at h
        · -- the key position sees a quote
          rename_i hx hq
          split at h
          · -- the key scan succeeded
            rename_i kp hkp
            obtain ⟨cs, hval, hstr⟩ := hs i kp hq hkp
            rw [hval] at h
            simp only at h
            split at h
            · -- `:`
              rename_i hx2 hcolon
              split at h
              · -- the value succeeded
                rename_i vp hvp
                split at h
                · -- `}`
                  rename_i hx3 hclose
                  cases h
                  obtain ⟨hvb, hvat⟩ := ihv _ childDepth hd vp hvp
                  constructor
                  · intro m hm
                    rcases List.mem_singleton.mp hm with rfl
                    exact hvb
                  · refine ⟨skipFrom bs vp.next, ?_, hclose, rfl⟩
                    exact Members.last
                      (Member.mk hstr (skipFrom_space bs kp.next) hcolon
                        (skipFrom_space bs (skipFrom bs kp.next + 1)) hvat)
                      (skipFrom_space bs vp.next)
                · -- `,`
                  rename_i hx3 hcomma
                  split at h
                  · rename_i t' ht'
                    cases h
                    obtain ⟨hvb, hvat⟩ := ihv _ childDepth hd vp hvp
                    obtain ⟨htb, k, hmembers, hcl, hnext⟩ :=
                      ihm (skipFrom bs (skipFrom bs vp.next + 1)) childDepth hd t' ht'
                    constructor
                    · intro m hm
                      rcases List.mem_cons.mp hm with rfl | hm
                      · exact hvb
                      · exact htb m hm
                    · refine ⟨k, ?_, hcl, hnext⟩
                      exact Members.cons
                        (Member.mk hstr (skipFrom_space bs kp.next) hcolon
                          (skipFrom_space bs (skipFrom bs kp.next + 1)) hvat)
                        (skipFrom_space bs vp.next) hcomma
                        (skipFrom_space bs (skipFrom bs vp.next + 1)) hmembers
                  all_goals cases h
                all_goals cases h
              all_goals cases h
            all_goals cases h
          all_goals cases h
        all_goals cases h

/-- A successful value at `i` is the grammar's value there, with its depth below
the limit. -/
theorem parseValue_sound (bs : Bytes) (hl : LiteralSound bs) (hn : NumberSound bs)
    (hs : StringSound bs) (i depth fuel : Nat) (hd : depth ≤ maxDepth)
    (p : Parsed i) (h : parseValue bs i depth fuel = .done p) :
    depth + Value.depth p.value ≤ maxDepth ∧
      ValueAt .strict bs i p.value p.next :=
  (soundAt_all bs hl hn hs fuel).1 i depth hd p h

/-- A successful element tail is an `Elems` derivation ending at its closing
bracket, with every child below the limit. -/
theorem parseElemsTail_sound (bs : Bytes) (hl : LiteralSound bs)
    (hn : NumberSound bs) (hs : StringSound bs) (i childDepth fuel : Nat)
    (hd : childDepth ≤ maxDepth) (t : ElemsTail i)
    (h : parseElemsTail bs i childDepth fuel = .done t) :
    (∀ v ∈ t.values, childDepth + Value.depth v ≤ maxDepth) ∧
      (∃ k, Elems .strict bs i t.values k ∧
        bs[k]? = some 0x5D ∧ t.next = k + 1) :=
  (soundAt_all bs hl hn hs fuel).2.1 i childDepth hd t h

/-- A successful member tail is a `Members` derivation ending at its closing
bracket, with every member's value below the limit. -/
theorem parseMembersTail_sound (bs : Bytes) (hl : LiteralSound bs)
    (hn : NumberSound bs) (hs : StringSound bs) (i childDepth fuel : Nat)
    (hd : childDepth ≤ maxDepth) (t : MembersTail i)
    (h : parseMembersTail bs i childDepth fuel = .done t) :
    (∀ m ∈ t.members, childDepth + Value.depth m.2 ≤ maxDepth) ∧
      (∃ k, Members .strict bs i t.members k ∧
        bs[k]? = some 0x7D ∧ t.next = k + 1) :=
  (soundAt_all bs hl hn hs fuel).2.2 i childDepth hd t h

/-! ## Moving a grammar end to the document's end -/

/-- `take` at or past the length is the whole byte string. -/
theorem take_eq_self_of_le {bs : Bytes} {n : Nat} (h : bs.length ≤ n) :
    bs.take n = bs := by
  apply ByteString.eq_of_toList_eq
  rw [ByteString.toList_take]
  exact List.take_of_length_le (by
    have := ByteString.toList_length bs
    have hl : bs.length = bs.size := rfl
    omega)

/-- `drop` at or past the length is empty. -/
theorem drop_eq_empty_of_le {bs : Bytes} {n : Nat} (h : bs.length ≤ n) :
    bs.drop n = ByteString.empty := by
  apply ByteString.eq_empty_of_data_toList
  rw [ByteString.data_toList_drop]
  exact data_toList_drop_eq_nil (by
    have hl : bs.length = bs.size := rfl
    omega)

/-- A grammar value whose end is at or past the document's end also spells the
same value ending exactly at the document's end.  Only a number's or a string's
end is not fixed by the grammar — both read the document's suffix — and for
those the lexeme and the closing quote are unchanged at the document's end. -/
theorem valueAt_at_length {m : Strictness} {bs : Bytes} {i : Nat} {v : Value}
    {j : Nat} (hi : i ≤ bs.length) (hj : bs.length ≤ j)
    (h : ValueAt m bs i v j) : ValueAt m bs i v bs.length := by
  cases h with
  | null hp =>
      have h4 : i + 4 ≤ bs.length := by
        simpa using hasPrefix_le hp
          (by simp : 0 < (ByteString.literal [0x6E, 0x75, 0x6C, 0x6C]).length)
      have hlen : i + 4 = bs.length := by omega
      rw [← hlen]
      exact ValueAt.null hp
  | true hp =>
      have h4 : i + 4 ≤ bs.length := by
        simpa using hasPrefix_le hp
          (by simp : 0 < (ByteString.literal [0x74, 0x72, 0x75, 0x65]).length)
      have hlen : i + 4 = bs.length := by omega
      rw [← hlen]
      exact ValueAt.true hp
  | false hp =>
      have h5 : i + 5 ≤ bs.length := by
        simpa using hasPrefix_le hp
          (by simp : 0 < (ByteString.literal [0x66, 0x61, 0x6C, 0x73, 0x65]).length)
      have hlen : i + 5 = bs.length := by omega
      rw [← hlen]
      exact ValueAt.false hp
  | number hn =>
      obtain ⟨hij, hnum⟩ := hn
      have htake : (bs.drop i).take (bs.length - i) = (bs.drop i).take (j - i) := by
        have h1 : (bs.drop i).take (bs.length - i) = bs.drop i :=
          take_eq_self_of_le (by rw [ByteString.length_drop]; omega)
        have h2 : (bs.drop i).take (j - i) = bs.drop i :=
          take_eq_self_of_le (by rw [ByteString.length_drop]; omega)
        rw [h1, h2]
      have hn' : NumberAt bs i bs.length := by
        refine ⟨hi, ?_⟩
        show RfcNumber ((bs.drop i).take (bs.length - i))
        rw [htake]
        exact hnum
      rw [← htake]
      exact ValueAt.number hn'
  | string hs =>
      obtain ⟨hq, rest, hchars, hdrop⟩ := hs
      have hrest : rest = ByteString.empty := by
        have hd : bs.drop j = ByteString.empty := drop_eq_empty_of_le hj
        rw [hdrop] at hd
        exact hd
      have hdrop' : bs.drop bs.length = rest := by
        rw [hrest]
        exact ByteString.drop_length bs
      exact ValueAt.string ⟨hq, rest, hchars, hdrop'⟩
  | array hl hb hr =>
      rename_i k vs
      have hk : k < bs.length := (ByteString.getElem?_eq_some_iff.mp hr).1
      have hkeq : k + 1 = bs.length := by omega
      rw [← hkeq]
      exact ValueAt.array hl hb hr
  | object hl hb hr =>
      rename_i k ms
      have hk : k < bs.length := (ByteString.getElem?_eq_some_iff.mp hr).1
      have hkeq : k + 1 = bs.length := by omega
      rw [← hkeq]
      exact ValueAt.object hl hb hr

/-- `skipFrom` at the document's end is the document's end. -/
theorem skipFrom_length (bs : Bytes) : skipFrom bs bs.length = bs.length := by
  rw [skipFrom_def, ByteString.drop_length, spaceRun_empty]
  omega

/-! ## The document corollary -/

/-- An accepted document is a `ValidDocument` within the nesting limit. -/
theorem fusedParse_sound_leaves (bs : Bytes) (hL : LeavesSound bs) :
    ∀ v : Value, fusedParse bs = .ok v →
      ValidDocument bs v ∧ Value.depth v ≤ maxDepth := by
  obtain ⟨hl, hn, hs⟩ := hL
  intro v h
  have hst := soundAt_all bs hl hn hs (docFuel bs)
  unfold fusedParse fusedParseWith at h
  dsimp only at h
  split at h
  · -- a parsed value: the trailing-data test decides acceptance
    rename_i p hp
    split at h
    · -- trailing data: a refusal, not an acceptance
      rename_i htrail
      unfold resolveRefusal at h
      split at h <;> cases h
    · -- end of document
      rename_i htrail
      cases h
      obtain ⟨hdepth, hvat⟩ := hst.1 (skipFrom bs 0) 0 (Nat.zero_le _) p hp
      have hi : skipFrom bs 0 ≤ bs.length :=
        skipFrom_le_length bs 0 (Nat.zero_le _)
      constructor
      · unfold ValidDocument
        rw [valid_iff_strict]
        by_cases hpnext : p.next ≤ bs.length
        · refine ⟨skipFrom bs 0, p.next, rfl, hvat, ?_⟩
          have hle : skipFrom bs p.next ≤ bs.length :=
            skipFrom_le_length bs p.next hpnext
          omega
        · have hj : bs.length ≤ p.next := by omega
          have hvat' : ValueAt .strict bs (skipFrom bs 0) p.value bs.length :=
            valueAt_at_length hi hj hvat
          refine ⟨skipFrom bs 0, bs.length, rfl, hvat', ?_⟩
          exact skipFrom_length bs
      · simpa using hdepth
  · -- a refusal
    rename_i r hr
    unfold resolveRefusal at h
    split at h <;> cases h
  · -- a depth verdict
    rename_i o ho
    unfold resolveDepth at h
    split at h <;> cases h
  · -- exhausted
    cases h

/-! ## The outcome range -/

/-- The fused parser never reports a construction or allocator status: every
branch of the single pass is a document verdict. -/
theorem fused_range_holds : fused_range := by
  constructor
  · intro bs v h
    unfold fusedParse fusedParseWith at h
    dsimp only at h
    split at h
    · split at h
      · unfold resolveRefusal at h
        split at h <;> cases h
      · cases h
    · unfold resolveRefusal at h
      split at h <;> cases h
    · unfold resolveDepth at h
      split at h <;> cases h
    · cases h
  · intro bs h
    unfold fusedParse fusedParseWith at h
    dsimp only at h
    split at h
    · split at h
      · unfold resolveRefusal at h
        split at h <;> cases h
      · cases h
    · unfold resolveRefusal at h
      split at h <;> cases h
    · unfold resolveDepth at h
      split at h <;> cases h
    · cases h

/-! ## Concrete witnesses

The document corollary is conditional on the leaf contracts, so these record the
parser's own verdicts on the listed documents: they show the recursion returns
the grammar's value on each shape, independent of the leaf hypotheses. -/

/-- `[1]` -/
example : fusedParse (ByteString.literal [0x5B, 0x31, 0x5D]) =
    .ok (.array [.number (ByteString.literal [0x31])]) := by
  decide +kernel

/-- `[[[]]]` -/
example : fusedParse (ByteString.literal [0x5B, 0x5B, 0x5B, 0x5D, 0x5D, 0x5D]) =
    .ok (.array [.array [.array []]]) := by
  decide +kernel

/-- `{"a":1}` -/
example : fusedParse
    (ByteString.literal [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D]) =
    .ok (.object [([0x61], .number (ByteString.literal [0x31]))]) := by
  decide +kernel

/-- `"a\nb"` -/
example : fusedParse
    (ByteString.literal [0x22, 0x61, 0x5C, 0x6E, 0x62, 0x22]) =
    .ok (.string [0x61, 0x0A, 0x62]) := by
  decide +kernel

/-- `true` -/
example : fusedParse (ByteString.literal [0x74, 0x72, 0x75, 0x65]) =
    .ok (.bool true) := by
  decide +kernel

-- Depth boundary sketch: `fusedParse (nestedDoc 1023) = .ok (nestedArray 1023)`
-- and `fusedParse (nestedDoc 1024) = .depthExceeded maxDepth` (the refusal is at
-- the 1025th opening bracket, offset `maxDepth`).  Both are statements about the
-- same recursion; the 1024-deep evaluation is left to the depth-boundary law.

#print axioms elemsDepth_le
#print axioms membersDepth_le
#print axioms soundAt_all
#print axioms parseValue_sound
#print axioms parseElemsTail_sound
#print axioms parseMembersTail_sound
#print axioms take_eq_self_of_le
#print axioms drop_eq_empty_of_le
#print axioms valueAt_at_length
#print axioms skipFrom_length
#print axioms fusedParse_sound_leaves
#print axioms fused_range_holds

end Zjson.ParserProof.ModelFused
