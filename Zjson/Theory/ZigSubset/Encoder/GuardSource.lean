/-
The shipped cycle/depth guard (`python/src/zigolean_dumps.zig:868-927`) against
D1's depth-then-cycle refusal and the committed abstract `GuardView` contract.

The guard state is not in M1: `ids`, `links`, `heads` and `depth` are the
shipped fields, `heads : Nat → Option Nat` is the `u16` bucket table with
`no_index = 65535` read as "no entry", and the link word packs the bucket in
the high 16 bits and the previous stack index in the low 16.  Two facts make
that packing exact rather than a wall: `bucketOf key < 128` and `depth ≤ 1024`
(pinned `:22`), so `b * 65536 + prev` unpacks with plain division and modulo.

Pinned source text: `guardPushSourceText` is `:895-910`, sha256
`09bc8911400ea7518e660d7f577d6fc57f043681287ae489389a75d99f9f7308`;
`guardPopSourceText` is `:921-926`, sha256
`e1a5b2adefe724d8f4cc4d6ce33023c9f9d5b02f34c0f281f939f3c712af8693`.
The whole file's sha256 is
`10bb34b0e96c166e87db4cad4a962250881fd5aa1cf2e417dce6afb1fef4384c`.

`GuardInv` carries one field beyond the literal shipped control flow,
`linkLt`: every link word below the stack top is either the `no_index` marker
or strictly below its own index.  It is what rules out a stale link word
pointing at a live index (a state the other fields admit, and on which both a
push and a pop would corrupt a bucket chain), it is preserved by `push` and
restored by `pop`, and it is what makes the walk strictly decreasing, hence
the `@truncate` in `push` exact.
-/
import Zjson.Theory.ZigSubset.Encoder.Obligations

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

/-- Exact text of `Guard.reset` (`python/src/zigolean_dumps.zig:880-882`). -/
def resetSourceText : String :=
  "    pub fn reset(self: *Guard) void {\n" ++
  "        self.depth = 0;\n" ++
  "    }\n"

/-- sha256 of `resetSourceText`. -/
def resetSha256 : String :=
  "dd8897e779bde730db5bff8c149dc0b7c2c681657996d17eeddba97b64ab44d6"

/-- Exact text of `Guard.bucketOf` (`python/src/zigolean_dumps.zig:887-890`). -/
def bucketOfSourceText : String :=
  "    inline fn bucketOf(key: usize) usize {\n" ++
  "        const mixed = (key >> 4) *% @as(usize, 0x9E37_79B9_7F4A_7C15);\n" ++
  "        return @intCast(mixed >> 57);\n" ++
  "    }\n"

/-- sha256 of `bucketOfSourceText`. -/
def bucketOfSha256 : String :=
  "974431ec59e4046afce24a42c3b676d3f5e8aaa0851b1537a4b0d7bba6cec0ee"

/-- Exact text of `Guard.push` (`python/src/zigolean_dumps.zig:895-910`). -/
def guardPushSourceText : String :=
  "    pub inline fn push(self: *Guard, id: *const anyopaque) EncodeError!usize {\n" ++
  "        if (self.depth >= max_depth) return error.DepthExceeded;\n" ++
  "        if (self.depth == 0) self.prepareBuckets();\n" ++
  "        const key = @intFromPtr(id);\n" ++
  "        const bucket = bucketOf(key);\n" ++
  "        var j = self.heads[bucket];\n" ++
  "        while (@as(usize, j) < self.depth) : (j = @truncate(self.links[j])) {\n" ++
  "            if (self.ids[j] == key) return error.CircularReference;\n" ++
  "        }\n" ++
  "        const index = self.depth;\n" ++
  "        self.ids[index] = key;\n" ++
  "        self.links[index] = (@as(u32, @intCast(bucket)) << 16) | @as(u32, self.heads[bucket]);\n" ++
  "        self.heads[bucket] = @intCast(index);\n" ++
  "        self.depth = index + 1;\n" ++
  "        return index;\n" ++
  "    }\n"

/-- sha256 of `guardPushSourceText`. -/
def guardPushSha256 : String :=
  "09bc8911400ea7518e660d7f577d6fc57f043681287ae489389a75d99f9f7308"

/-- Exact text of `Guard.prepareBuckets` (`python/src/zigolean_dumps.zig:914-916`). -/
def prepareBucketsSourceText : String :=
  "    noinline fn prepareBuckets(self: *Guard) void {\n" ++
  "        @memset(self.heads[0..], no_index);\n" ++
  "    }\n"

/-- sha256 of `prepareBucketsSourceText`. -/
def prepareBucketsSha256 : String :=
  "715f9c1cd07df7bd998f75b2bbd7f57a879d2c1af10d92071e50285248de364e"

/-- Exact text of `Guard.pop` (`python/src/zigolean_dumps.zig:921-926`). -/
def guardPopSourceText : String :=
  "    pub inline fn pop(self: *Guard) void {\n" ++
  "        if (self.depth == 0) return;\n" ++
  "        self.depth -= 1;\n" ++
  "        const link = self.links[self.depth];\n" ++
  "        self.heads[@as(usize, link >> 16)] = @truncate(link);\n" ++
  "    }\n"

/-- sha256 of `guardPopSourceText`. -/
def guardPopSha256 : String :=
  "e1a5b2adefe724d8f4cc4d6ce33023c9f9d5b02f34c0f281f939f3c712af8693"

/-! ## The guard state -/

/-- The shipped `Guard` live fields (`dumps:868-927`): the stack of container
keys, the packed link word per stack index, the bucket heads (absent entry is
`no_index`), and the stack depth. -/
structure GuardState where
  ids : Nat → Nat
  links : Nat → Nat
  heads : Nat → Option Nat
  depth : Nat

/-- The open-container stack, outermost first. -/
def GuardState.stackKeys (g : GuardState) : List Nat := (List.range g.depth).map g.ids

/-- A key is currently on the open-container stack. -/
def GuardState.inStack (g : GuardState) (key : Nat) : Prop := key ∈ g.stackKeys

instance instDecidableInStack (g : GuardState) (key : Nat) : Decidable (g.inStack key) :=
  inferInstanceAs (Decidable (key ∈ g.stackKeys))

/-- The empty guard, the state of a fresh document. -/
def GuardState.empty : GuardState :=
  { ids := fun _ => 0, links := fun _ => 0, heads := fun _ => none, depth := 0 }

/-- Membership in `List.range` as a bound. -/
theorem mem_range_iff {m n : Nat} : m ∈ List.range n ↔ m < n := by
  rw [List.range_eq_range', List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro h
    exact ⟨m, h, by simp⟩

/-- Stack membership as an index below the top. -/
theorem mem_stackKeys_iff {g : GuardState} {key : Nat} :
    key ∈ g.stackKeys ↔ ∃ j, j < g.depth ∧ g.ids j = key := by
  rw [GuardState.stackKeys, List.mem_map]
  constructor
  · rintro ⟨j, hj, hid⟩
    exact ⟨j, mem_range_iff.mp hj, hid⟩
  · rintro ⟨j, hj, hid⟩
    exact ⟨j, mem_range_iff.mpr hj, hid⟩

/-! ## The bucket hash -/

/-- The bucket of one container address: the low four bits are shifted away,
the rest is multiplied by the 64-bit golden-ratio constant with wrapping
arithmetic, and the top seven bits are the bucket. -/
def bucketOf (key : Nat) : Nat :=
  (((key / 16) * 0x9E3779B97F4A7C15) % 2 ^ 64) / 2 ^ 57

/-- The bucket index is seven bits wide. -/
theorem bucketOf_lt (key : Nat) : bucketOf key < 128 := by
  have hmod : (key / 16 * 0x9E3779B97F4A7C15) % 2 ^ 64 < 2 ^ 64 :=
    Nat.mod_lt _ (by decide : 0 < 2 ^ 64)
  have h64 : (2 : Nat) ^ 64 = 128 * 2 ^ 57 := by decide
  unfold bucketOf
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 57)]
  rw [h64] at hmod
  exact hmod

/-! ## Chains, packed links, and the invariant -/

/-- Walk a bucket chain: from stack index `j`, visit `j` and continue at the
low 16 bits of its link word while the index is below the stack top. -/
def chainAux (g : GuardState) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, j =>
      if j < g.depth then j :: chainAux g fuel (g.links j % 65536) else []

/-- The chain of one bucket, from its head. -/
def GuardState.chain (g : GuardState) (bucket : Nat) : List Nat :=
  match g.heads bucket with
  | none => []
  | some j => chainAux g g.depth j

theorem chain_none {g : GuardState} {b : Nat} (h : g.heads b = none) : g.chain b = [] := by
  simp [GuardState.chain, h]

theorem chain_some {g : GuardState} {b j : Nat} (h : g.heads b = some j) :
    g.chain b = chainAux g g.depth j := by
  simp [GuardState.chain, h]

/-- The packed link word unpacks exactly under the depth and bucket bounds:
the high 16 bits are the bucket, the low 16 bits the previous index, and the
word fits a `u32`. -/
theorem packedLink_unpack {b prev : Nat} (hb : b < 128) (hp : prev < 1024) :
    (b * 65536 + prev) / 65536 = b ∧ (b * 65536 + prev) % 65536 = prev ∧
      b * 65536 + prev < 2 ^ 32 := by
  have hp' : prev < 65536 := by omega
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_comm b 65536, Nat.mul_add_div (by decide : 0 < 65536) b prev,
      Nat.div_eq_of_lt hp', Nat.add_zero]
  · rw [Nat.mul_comm b 65536, Nat.mul_add_mod, Nat.mod_eq_of_lt hp']
  · rw [h32]; omega

/-- The guard invariant.  Every head and chain member is below the top, chains
are strictly decreasing and follow the link words, a stack index is on the
chain of exactly its own bucket, each link word's bucket field is the index's
bucket, keys are distinct, and every link word below the top is either
`no_index` or strictly below its own index. -/
structure GuardInv (g : GuardState) : Prop where
  depthLe : g.depth ≤ 1024
  headsBound : ∀ b j, g.heads b = some j → j < g.depth
  chainBound : ∀ b j, j ∈ g.chain b → j < g.depth
  chainDesc : ∀ b k j j', (g.chain b)[k]? = some j → (g.chain b)[k + 1]? = some j' → j' < j
  chainStep : ∀ b k j j', (g.chain b)[k]? = some j → (g.chain b)[k + 1]? = some j' →
    g.links j % 65536 = j'
  chainExact : ∀ b j, j < g.depth → (j ∈ g.chain b ↔ bucketOf (g.ids j) = b)
  linkBucket : ∀ j, j < g.depth → g.links j / 65536 = bucketOf (g.ids j)
  idsInj : ∀ j k, j < g.depth → k < g.depth → g.ids j = g.ids k → j = k
  linkLt : ∀ j, j < g.depth →
    g.links j % 65536 = 65535 ∨ g.links j % 65536 < j
  emptyHeads : g.depth = 0 → ∀ b, g.heads b = none

/-! ## Clearing the bucket heads -/

/-- `prepareBuckets`: the first container of a document clears every head
(`@memset(self.heads[0..], no_index)`); the model's absent entry is the same
state because every head read is compared against `depth ≤ 1024`. -/
def prepareBuckets (g : GuardState) : GuardState := { g with heads := fun _ => none }

/-- Pushing the first container of a document: the cleared head table still
satisfies the invariant (every chain is empty at depth zero). -/
theorem prepareBuckets_spec {g : GuardState} (hd : g.depth = 0)
    (hinv : GuardInv g) :
    GuardInv (prepareBuckets g) ∧ ∀ b, (prepareBuckets g).heads b = none := by
  refine ⟨?_, fun b => rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [prepareBuckets] using hinv.depthLe
  · intro b j hj
    simpa [prepareBuckets] using hj
  · intro b j hj
    rw [chain_none (g := prepareBuckets g) (b := b) rfl] at hj
    simp at hj
  · intro b k j j' h1 h2
    rw [chain_none (g := prepareBuckets g) (b := b) rfl] at h1
    simp at h1
  · intro b k j j' h1 h2
    rw [chain_none (g := prepareBuckets g) (b := b) rfl] at h1
    simp at h1
  · intro b j hj
    simp [prepareBuckets, hd] at hj
  · intro j hj
    simp [prepareBuckets, hd] at hj
  · intro j k hj hk
    simp [prepareBuckets, hd] at hj
  · intro j hj
    simp [prepareBuckets, hd] at hj
  · intro _ b
    rfl

/-! ## The walk with explicit fuel and bound -/

/-- The same walk with the bound and the link function explicit, so its
properties are inductions on the fuel alone. -/
def walkN (bound : Nat) (link : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, j => if j < bound then j :: walkN bound link fuel (link j % 65536) else []

theorem walkN_succ (bound : Nat) (link : Nat → Nat) (f j : Nat) :
    walkN bound link (f + 1) j =
      if j < bound then j :: walkN bound link f (link j % 65536) else [] := rfl

theorem chainAux_succ (g : GuardState) (f j : Nat) :
    chainAux g (f + 1) j =
      if j < g.depth then j :: chainAux g f (g.links j % 65536) else [] := by
  simp [chainAux]

theorem chainAux_eq_walkN (g : GuardState) :
    ∀ fuel j, chainAux g fuel j = walkN g.depth g.links fuel j
  | 0, _ => rfl
  | fuel + 1, j => by
      rw [chainAux_succ, walkN_succ]
      by_cases h : j < g.depth
      · rw [if_pos h, if_pos h, chainAux_eq_walkN g fuel]
      · rw [if_neg h, if_neg h]

theorem walkN_nil_of_not_lt {bound : Nat} {link : Nat → Nat} {j : Nat}
    (h : ¬ j < bound) : ∀ f, walkN bound link f j = [] := by
  intro f
  induction f with
  | zero => rfl
  | succ f ih => rw [walkN_succ, if_neg h]

theorem walkN_mem_lt {bound : Nat} {link : Nat → Nat}
    (hok : ∀ j, j < bound → link j % 65536 = 65535 ∨ link j % 65536 < j)
    (hbound : bound ≤ 65535) :
    ∀ {f j x}, j < bound → x ∈ walkN bound link f j → x < bound := by
  intro f
  induction f with
  | zero =>
      intro j x _ hx
      simp [walkN] at hx
  | succ f ih =>
      intro j x hj hx
      rw [walkN_succ, if_pos hj] at hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hj
      · rcases hok j hj with hp | hp
        · rw [hp, walkN_nil_of_not_lt (by omega)] at h
          exact absurd h (List.not_mem_nil)
        · exact ih (by omega : link j % 65536 < bound) h

theorem walkN_bound_congr {bound bound' : Nat} {link link' : Nat → Nat}
    (hle : bound ≤ bound') (hbound' : bound' ≤ 65535)
    (hok : ∀ j, j < bound → link j % 65536 = 65535 ∨ link j % 65536 < j)
    (hlinks : ∀ j, j < bound → link' j = link j) :
    ∀ {f j}, j < bound → walkN bound link f j = walkN bound' link' f j := by
  intro f
  induction f with
  | zero =>
      intro j _
      rfl
  | succ f ih =>
      intro j hj
      have hj' : j < bound' := by omega
      rw [walkN_succ, walkN_succ, if_pos hj, if_pos hj', hlinks j hj]
      rcases hok j hj with hp | hp
      · rw [hp, walkN_nil_of_not_lt (by omega), walkN_nil_of_not_lt (by omega)]
      · exact congrArg (j :: ·) (ih (by omega : link j % 65536 < bound))

/-- Starting at `j` with at least `j + 1` fuel, the walk is saturated: every
step strictly lowers the index, so extra fuel never matters. -/
theorem walkN_sat {bound : Nat} {link : Nat → Nat}
    (hok : ∀ j, j < bound → link j % 65536 = 65535 ∨ link j % 65536 < j)
    (hbound : bound ≤ 65535) :
    ∀ j, j < bound → ∀ f, j + 1 ≤ f → walkN bound link f j = walkN bound link (j + 1) j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj f hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [show walkN bound link (f' + 1) j
        = j :: walkN bound link f' (link j % 65536) from by rw [walkN_succ, if_pos hj]]
      rw [show walkN bound link (j + 1) j
        = j :: walkN bound link j (link j % 65536) from by rw [walkN_succ, if_pos hj]]
      rcases hok j hj with hp | hp
      · rw [hp, walkN_nil_of_not_lt (by omega), walkN_nil_of_not_lt (by omega)]
      · exact congrArg (j :: ·)
          ((ih (link j % 65536) hp (by omega) f' (by omega)).trans
            (ih (link j % 65536) hp (by omega) j (by omega)).symm)

theorem walkN_sat_of_le {bound : Nat} {link : Nat → Nat}
    (hok : ∀ j, j < bound → link j % 65536 = 65535 ∨ link j % 65536 < j)
    (hbound : bound ≤ 65535) {j f f' : Nat} (hj : j < bound)
    (hf : j + 1 ≤ f) (hf' : j + 1 ≤ f') :
    walkN bound link f j = walkN bound link f' j :=
  (walkN_sat hok hbound j hj f hf).trans (walkN_sat hok hbound j hj f' hf').symm

/-- A chain starting above the top is empty. -/
theorem chainAux_eq_nil_of_not_lt {g : GuardState} {j : Nat} (h : ¬ j < g.depth)
    (f : Nat) : chainAux g f j = [] := by
  induction f with
  | zero => rfl
  | succ f ih => rw [chainAux_succ, if_neg h]

/-- A chain below the top, in cons form. -/
theorem chainAux_cons_at {g : GuardState} (f j : Nat) (h : j < g.depth) :
    chainAux g (f + 1) j = j :: chainAux g f (g.links j % 65536) := by
  rw [chainAux_succ, if_pos h]

/-- One step of a chain at the stack depth. -/
theorem chainAux_depth_succ {g : GuardState} {j : Nat} (h : j < g.depth) :
    chainAux g g.depth j = j :: chainAux g (g.depth - 1) (g.links j % 65536) := by
  have hk : g.depth = (g.depth - 1) + 1 := (Nat.succ_pred_eq_of_pos (by omega)).symm
  exact (congrArg (fun D => chainAux g D j) hk).trans (chainAux_cons_at (g.depth - 1) j h)

/-- Every member of a chain that starts below `h` is itself below `h`. -/
theorem chainAux_mem_lt_of_lt {g : GuardState} (hinv : GuardInv g) :
    ∀ {f p h : Nat}, p < h → h ≤ g.depth → ∀ x ∈ chainAux g f p, x < h := by
  intro f
  induction f with
  | zero => intro p h _ _ x hx; simp [chainAux] at hx
  | succ f ih =>
      intro p h hph hhd x hx
      have hpd : p < g.depth := by omega
      rw [chainAux_succ, if_pos hpd] at hx
      rcases List.mem_cons.mp hx with hmem' | hmem'
      · exact hmem' ▸ hph
      · rcases hinv.linkLt p hpd with hp | hp
        · rw [hp, chainAux_eq_nil_of_not_lt (by have := hinv.depthLe; omega)] at hmem'
          exact absurd hmem' (List.not_mem_nil)
        · exact ih (by omega : g.links p % 65536 < h) hhd x hmem'

/-- Members of a walk are below every start that is below the top. -/
theorem chainAux_mem_lt_of_links {g : GuardState}
    (hok : ∀ j, j < g.depth → g.links j % 65536 = 65535 ∨ g.links j % 65536 < j)
    (hble : g.depth ≤ 65535) :
    ∀ {f j x}, j < g.depth → x ∈ chainAux g f j → x < g.depth := by
  intro f
  induction f with
  | zero =>
      intro j x _ hx
      simp [chainAux] at hx
  | succ f ih =>
      intro j x hj hx
      rw [chainAux_cons_at f j hj] at hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hj
      · rcases hok j hj with hp | hp
        · rw [hp, chainAux_eq_nil_of_not_lt (by omega)] at h
          exact absurd h (List.not_mem_nil)
        · exact ih (by omega : g.links j % 65536 < g.depth) h

/-- Consecutive chain members strictly decrease and are related by the link
word of the earlier one. -/
theorem chainAux_desc_step {g : GuardState}
    (hok : ∀ j, j < g.depth → g.links j % 65536 = 65535 ∨ g.links j % 65536 < j)
    (hble : g.depth ≤ 65535) :
    ∀ {f j k a b}, (chainAux g f j)[k]? = some a → (chainAux g f j)[k + 1]? = some b →
      b < a ∧ g.links a % 65536 = b := by
  intro f
  induction f with
  | zero =>
      intro j k a b h1 h2
      simp [chainAux] at h1
  | succ f ih =>
      intro j k a b h1 h2
      by_cases hj : j < g.depth
      · rw [chainAux_cons_at f j hj] at h1 h2
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
            subst h1
            simp only [List.getElem?_cons_succ] at h2
            rcases hok j hj with hp | hp
            · rw [hp, chainAux_eq_nil_of_not_lt (by omega)] at h2
              simp at h2
            · cases f with
              | zero =>
                  rw [show chainAux g 0 (g.links j % 65536) = [] from rfl] at h2
                  simp at h2
              | succ f' =>
                  rw [chainAux_cons_at f' (g.links j % 65536) (by omega)] at h2
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
                  subst h2
                  exact ⟨hp, rfl⟩
        | succ k =>
            simp only [List.getElem?_cons_succ] at h1 h2
            exact ih h1 h2
      · rw [chainAux_eq_nil_of_not_lt hj] at h1
        simp at h1

theorem chainBound_of {g : GuardState}
    (hlt : ∀ j, j < g.depth → g.links j % 65536 = 65535 ∨ g.links j % 65536 < j)
    (hble : g.depth ≤ 65535)
    (hhb : ∀ b j, g.heads b = some j → j < g.depth) {b j : Nat}
    (hj : j ∈ g.chain b) : j < g.depth := by
  cases hh : g.heads b with
  | none =>
      rw [chain_none hh] at hj
      exact absurd hj (List.not_mem_nil)
  | some h =>
      rw [chain_some hh] at hj
      exact chainAux_mem_lt_of_links hlt hble (hhb b h hh) hj

theorem chainDesc_of {g : GuardState}
    (hlt : ∀ j, j < g.depth → g.links j % 65536 = 65535 ∨ g.links j % 65536 < j)
    (hble : g.depth ≤ 65535) {b k j j' : Nat}
    (h1 : (g.chain b)[k]? = some j) (h2 : (g.chain b)[k + 1]? = some j') : j' < j := by
  cases hh : g.heads b with
  | none =>
      rw [chain_none hh] at h1
      simp at h1
  | some h =>
      rw [chain_some hh] at h1 h2
      exact (chainAux_desc_step hlt hble h1 h2).1

theorem chainStep_of {g : GuardState}
    (hlt : ∀ j, j < g.depth → g.links j % 65536 = 65535 ∨ g.links j % 65536 < j)
    (hble : g.depth ≤ 65535) {b k j j' : Nat}
    (h1 : (g.chain b)[k]? = some j) (h2 : (g.chain b)[k + 1]? = some j') :
    g.links j % 65536 = j' := by
  cases hh : g.heads b with
  | none =>
      rw [chain_none hh] at h1
      simp at h1
  | some h =>
      rw [chain_some hh] at h1 h2
      exact (chainAux_desc_step hlt hble h1 h2).2

/-- A chain is saturated in its fuel: two fuels above the start give the same
walk. -/
theorem chainAux_sat {g : GuardState} (hinv : GuardInv g) {j f f' : Nat}
    (hj : j < g.depth) (hf : j + 1 ≤ f) (hf' : j + 1 ≤ f') :
    chainAux g f j = chainAux g f' j := by
  rw [chainAux_eq_walkN, chainAux_eq_walkN]
  exact walkN_sat_of_le hinv.linkLt (by have := hinv.depthLe; omega) hj hf hf'

/-! ## The shipped push/pop, and the walk as a recursion -/

/-- The source's push, with the state the model records. -/
def pushState (g : GuardState) (idx key b prev : Nat) : GuardState where
  ids := fun j => if j = idx then key else g.ids j
  links := fun j => if j = idx then b * 65536 + prev else g.links j
  heads := fun c => if c = b then some idx else g.heads c
  depth := idx + 1

theorem pushState_ids_self (g : GuardState) (idx key b prev : Nat) :
    (pushState g idx key b prev).ids idx = key := by simp [pushState]

theorem pushState_ids_ne {g : GuardState} {idx key b prev : Nat} {j : Nat}
    (h : j ≠ idx) : (pushState g idx key b prev).ids j = g.ids j := by
  simp [pushState, h]

theorem pushState_links_self (g : GuardState) (idx key b prev : Nat) :
    (pushState g idx key b prev).links idx = b * 65536 + prev := by simp [pushState]

theorem pushState_links_ne {g : GuardState} {idx key b prev : Nat} {j : Nat}
    (h : j ≠ idx) : (pushState g idx key b prev).links j = g.links j := by
  simp [pushState, h]

theorem pushState_heads_self (g : GuardState) (idx key b prev : Nat) :
    (pushState g idx key b prev).heads b = some idx := by simp [pushState]

theorem pushState_heads_ne {g : GuardState} {idx key b prev : Nat} {c : Nat}
    (h : c ≠ b) : (pushState g idx key b prev).heads c = g.heads c := by
  simp [pushState, h]

theorem pushState_depth (g : GuardState) (idx key b prev : Nat) :
    (pushState g idx key b prev).depth = idx + 1 := rfl

/-- The source's cycle scan: from a bucket head, follow the link words while
the index is below the top, refusing on a repeated key. -/
def guardWalkGo (g : GuardState) (key : Nat) : Nat → Nat → Except SourceError Unit
  | 0, _ => .ok ()
  | fuel + 1, j =>
      if j < g.depth then
        if g.ids j = key then .error .circularReference
        else guardWalkGo g key fuel (g.links j % 65536)
      else .ok ()

theorem guardWalkGo_zero (g : GuardState) (key j : Nat) :
    guardWalkGo g key 0 j = .ok () := rfl

theorem guardWalkGo_succ (g : GuardState) (key f j : Nat) :
    guardWalkGo g key (f + 1) j =
      if j < g.depth then
        (if g.ids j = key then .error .circularReference
         else guardWalkGo g key f (g.links j % 65536))
      else .ok () := rfl

theorem guardWalkGo_ok_of_not_lt {g : GuardState} {key j : Nat} (h : ¬ j < g.depth) :
    ∀ f, guardWalkGo g key f j = .ok () := by
  intro f
  induction f with
  | zero => exact guardWalkGo_zero g key j
  | succ f ih => rw [guardWalkGo_succ, if_neg h]

/-- `guardWalk` from a bucket head with the stack depth as fuel. -/
def guardWalk (g : GuardState) (key : Nat) (bucket : Nat) : Except SourceError Unit :=
  guardWalkGo g key g.depth ((g.heads bucket).getD 65535)

/-- The state a push starts from: the head table is only stale at depth zero. -/
def guardPrepared (g : GuardState) : GuardState :=
  if g.depth = 0 then prepareBuckets g else g

/-- The push after the depth check: bucket hash, scan, packed link. -/
def guardPushGo (g : GuardState) (key : Nat) : Except SourceError (Nat × GuardState) :=
  let b := bucketOf key
  match guardWalk g key b with
  | .error e => .error e
  | .ok () => .ok (g.depth, pushState g g.depth key b ((g.heads b).getD 65535))

theorem guardPushGo_eq (g : GuardState) (key : Nat) :
    guardPushGo g key =
      match guardWalk g key (bucketOf key) with
      | .error e => .error e
      | .ok () => .ok (g.depth, pushState g g.depth key (bucketOf key)
          ((g.heads (bucketOf key)).getD 65535)) := rfl

/-- `Guard.push` in source order: depth check, head clear at depth zero, bucket
hash, cycle scan from the bucket head, then the packed link and new head. -/
def guardPushSource (g : GuardState) (key : Nat) : Except SourceError (Nat × GuardState) :=
  if 1024 ≤ g.depth then .error .depthExceeded else guardPushGo (guardPrepared g) key

/-- The source's pop result, with the `u16` truncation of the link word as the
model's absence marker. -/
def popState (g : GuardState) (d link : Nat) : GuardState where
  ids := g.ids
  links := g.links
  heads := fun b => if b = link / 65536 then
      (if link % 65536 = 65535 then none else some (link % 65536))
    else g.heads b
  depth := d

/-- `Guard.pop`: the top link word names its bucket and the previous head. -/
def guardPopSource (g : GuardState) : GuardState :=
  if g.depth = 0 then g
  else popState g (g.depth - 1) (g.links (g.depth - 1))

/-! ## Prepared-state facts -/

theorem guardPrepared_depth (g : GuardState) : (guardPrepared g).depth = g.depth := by
  by_cases h0 : g.depth = 0
  · rw [guardPrepared, if_pos h0]; rfl
  · rw [guardPrepared, if_neg h0]

theorem guardPrepared_ids (g : GuardState) (j : Nat) :
    (guardPrepared g).ids j = g.ids j := by
  by_cases h0 : g.depth = 0
  · rw [guardPrepared, if_pos h0]; rfl
  · rw [guardPrepared, if_neg h0]

theorem guardPrepared_links (g : GuardState) (j : Nat) :
    (guardPrepared g).links j = g.links j := by
  by_cases h0 : g.depth = 0
  · rw [guardPrepared, if_pos h0]; rfl
  · rw [guardPrepared, if_neg h0]

theorem guardPrepared_inv {g : GuardState} (hinv : GuardInv g) :
    GuardInv (guardPrepared g) := by
  by_cases h0 : g.depth = 0
  · rw [guardPrepared, if_pos h0]
    exact (prepareBuckets_spec h0 hinv).1
  · rw [guardPrepared, if_neg h0]
    exact hinv

/-! ## The walk's outcome set and exactness -/

/-- The scan only ever succeeds or refuses a circular reference. -/
theorem guardWalkGo_cases (g : GuardState) (key : Nat) :
    ∀ f j, guardWalkGo g key f j = .ok () ∨
      guardWalkGo g key f j = .error .circularReference := by
  intro f
  induction f with
  | zero => intro j; exact Or.inl rfl
  | succ f ih =>
      intro j
      rw [guardWalkGo_succ]
      by_cases hd : j < g.depth
      · rw [if_pos hd]
        by_cases hk : g.ids j = key
        · exact Or.inr (by rw [if_pos hk])
        · rw [if_neg hk]
          exact ih (g.links j % 65536)
      · rw [if_neg hd]
        exact Or.inl rfl

theorem guardWalk_cases (g : GuardState) (key bucket : Nat) :
    guardWalk g key bucket = .ok () ∨
      guardWalk g key bucket = .error .circularReference :=
  guardWalkGo_cases g key g.depth ((g.heads bucket).getD 65535)

/-- The scan reports a repeat exactly when the walk meets the key. -/
theorem guardWalkGo_error_iff {g : GuardState} (hinv : GuardInv g) {key : Nat} :
    ∀ {f j : Nat}, j < f → j < g.depth →
      (guardWalkGo g key f j = .error .circularReference ↔
        ∃ x, x ∈ walkN g.depth g.links f j ∧ g.ids x = key) := by
  intro f
  induction f with
  | zero =>
      intro j hjf _
      omega
  | succ f ih =>
      intro j hjf hjd
      rw [guardWalkGo_succ, if_pos hjd]
      by_cases hid : g.ids j = key
      · rw [if_pos hid]
        constructor
        · intro _
          exact ⟨j, by rw [walkN_succ, if_pos hjd]; exact List.mem_cons_self .., hid⟩
        · intro _; rfl
      · rw [if_neg hid]
        rcases hinv.linkLt j hjd with hp | hp
        · rw [hp, guardWalkGo_ok_of_not_lt (by have := hinv.depthLe; omega)]
          constructor
          · intro h; cases h
          · rintro ⟨x, hx, hxid⟩
            rw [walkN_succ, if_pos hjd, hp,
              walkN_nil_of_not_lt (by have := hinv.depthLe; omega)] at hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact absurd hxid hid
            · exact absurd hx' (List.not_mem_nil)
        · have hp_lt : g.links j % 65536 < f := by omega
          have hp_d : g.links j % 65536 < g.depth := by omega
          rw [ih hp_lt hp_d]
          constructor
          · rintro ⟨x, hx, hxid⟩
            exact ⟨x, by
              rw [walkN_succ, if_pos hjd]
              exact List.mem_cons_of_mem j hx, hxid⟩
          · rintro ⟨x, hx, hxid⟩
            rw [walkN_succ, if_pos hjd] at hx
            rcases List.mem_cons.mp hx with hsame | hmem
            · exact absurd (hsame ▸ hxid) hid
            · exact ⟨x, hmem, hxid⟩

/-- **The bucket-chain scan**: the shipped scan refuses exactly the keys on the
open-container stack; the chain visits precisely the same-bucket positions. -/
theorem guardWalk_error_iff {g : GuardState} (hinv : GuardInv g) {key : Nat} :
    guardWalk g key (bucketOf key) = .error .circularReference ↔ g.inStack key := by
  rw [guardWalk]
  change (guardWalkGo g key g.depth ((g.heads (bucketOf key)).getD 65535)
      = .error .circularReference) ↔ key ∈ g.stackKeys
  cases hh : g.heads (bucketOf key) with
  | none =>
      simp only [hh, Option.getD_none]
      constructor
      · intro h
        rw [guardWalkGo_ok_of_not_lt (by have := hinv.depthLe; omega)] at h
        cases h
      · intro hmem
        obtain ⟨j, hj, hid⟩ := mem_stackKeys_iff.mp hmem
        have hmem' : j ∈ g.chain (bucketOf key) :=
          (hinv.chainExact (bucketOf key) j hj).mpr (by rw [hid])
        rw [chain_none hh] at hmem'
        exact absurd hmem' (List.not_mem_nil)
  | some h =>
      simp only [hh, Option.getD_some]
      have hhlt : h < g.depth := hinv.headsBound (bucketOf key) h hh
      have hchain : g.chain (bucketOf key) = walkN g.depth g.links g.depth h := by
        rw [chain_some (g := g) (b := bucketOf key) (j := h) hh, chainAux_eq_walkN]
      rw [guardWalkGo_error_iff hinv hhlt hhlt]
      constructor
      · rintro ⟨x, hx, hxid⟩
        refine mem_stackKeys_iff.mpr ⟨x, hinv.chainBound (bucketOf key) x ?_, hxid⟩
        rw [hchain]; exact hx
      · intro hmem
        obtain ⟨j, hj, hid⟩ := mem_stackKeys_iff.mp hmem
        refine ⟨j, ?_, hid⟩
        rw [← hchain]
        exact (hinv.chainExact (bucketOf key) j hj).mpr (by rw [hid])

/-! ## State-frame lemmas for the bucket chains -/

/-- A push changes only the new index's link word; below the old top the
walk is unchanged. -/
theorem chainAux_push_frame {gs g' : GuardState} (hinv : GuardInv gs)
    (hdepth' : g'.depth = gs.depth + 1)
    (hlinks : ∀ j, j < gs.depth → g'.links j = gs.links j)
    {f j : Nat} (hj : j < gs.depth) :
    chainAux g' f j = chainAux gs f j := by
  rw [chainAux_eq_walkN, chainAux_eq_walkN, hdepth']
  exact (walkN_bound_congr (bound := gs.depth) (bound' := gs.depth + 1)
    (link := gs.links) (link' := g'.links) (by omega)
    (by have := hinv.depthLe; omega) hinv.linkLt hlinks hj).symm

/-- A pop lowers the top; below the new top the walk is unchanged. -/
theorem chainAux_pop_frame {gs g' : GuardState}
    (hdepth' : g'.depth = gs.depth - 1)
    (hlinks : ∀ j, j < gs.depth - 1 → g'.links j = gs.links j)
    (hinv : GuardInv gs)
    {f j : Nat} (hj : j < gs.depth - 1) :
    chainAux g' f j = chainAux gs f j := by
  rw [chainAux_eq_walkN, chainAux_eq_walkN, hdepth']
  have hok : ∀ j, j < gs.depth - 1 →
      g'.links j % 65536 = 65535 ∨ g'.links j % 65536 < j := by
    intro j hj
    rw [hlinks j hj]
    exact hinv.linkLt j (by omega)
  exact walkN_bound_congr (bound := gs.depth - 1) (bound' := gs.depth)
    (link := g'.links) (link' := gs.links) (by omega)
    (by have := hinv.depthLe; omega) hok
    (fun j hj => (hlinks j hj).symm) hj

/-- The head of a bucket is the largest index on its chain. -/
theorem chain_max_head {g : GuardState} (hinv : GuardInv g) {b j : Nat}
    (hj : j < g.depth) (hmem : j ∈ g.chain b)
    (hmax : ∀ x ∈ g.chain b, x ≤ j) : g.heads b = some j := by
  cases hh : g.heads b with
  | none =>
      rw [chain_none hh] at hmem
      exact absurd hmem (List.not_mem_nil)
  | some h =>
      have hhlt : h < g.depth := hinv.headsBound b h hh
      have hchain : g.chain b = h :: chainAux g (g.depth - 1) (g.links h % 65536) := by
        rw [chain_some (g := g) (b := b) (j := h) hh, chainAux_depth_succ hhlt]
      rw [hchain] at hmem
      rcases List.mem_cons.mp hmem with hsame | hlater
      · simpa [hsame] using hh
      · exfalso
        have hle : h ≤ j := hmax h (by rw [hchain]; exact List.mem_cons_self ..)
        rcases hinv.linkLt h hhlt with hp | hp
        · rw [hp, chainAux_eq_nil_of_not_lt (by have := hinv.depthLe; omega)] at hlater
          exact absurd hlater (List.not_mem_nil)
        · have hlt : j < h :=
            chainAux_mem_lt_of_lt (f := g.depth - 1) (p := g.links h % 65536) (h := h)
              hinv hp (by omega) j hlater
          omega

/-! ## The push's invariant -/

/-- The chain of the pushed bucket is the new index followed by the old chain. -/
theorem pushState_chain_self {gs : GuardState} (hinv : GuardInv gs) {key b idx prev : Nat}
    (hidx : idx = gs.depth) (hprev : prev = (gs.heads b).getD 65535) :
    (pushState gs idx key b prev).chain b = idx :: gs.chain b := by
  have hprev65536 : prev < 65536 := by
    rw [hprev]
    cases hh : gs.heads b with
    | none => simp
    | some h => rw [Option.getD_some]; have h1 := hinv.headsBound b h hh
                have h2 := hinv.depthLe; omega
  have hidxlt : idx < (pushState gs idx key b prev).depth := by
    rw [pushState_depth]; omega
  have hmod : (pushState gs idx key b prev).links idx % 65536
      = (gs.heads b).getD 65535 := by
    rw [pushState_links_self, Nat.mul_comm b 65536, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hprev65536, hprev]
  calc (pushState gs idx key b prev).chain b
      = chainAux (pushState gs idx key b prev) (idx + 1) idx := by
        rw [chain_some (g := pushState gs idx key b prev) (b := b) (j := idx)
          (pushState_heads_self gs idx key b prev), pushState_depth]
    _ = idx :: chainAux (pushState gs idx key b prev) idx
          ((pushState gs idx key b prev).links idx % 65536) := by
        exact chainAux_cons_at idx idx hidxlt
    _ = idx :: chainAux (pushState gs idx key b prev) idx ((gs.heads b).getD 65535) := by
        rw [hmod]
    _ = idx :: gs.chain b := by
        congr 1
        cases hh : gs.heads b with
        | none =>
            rw [chain_none hh, Option.getD_none,
              chainAux_eq_nil_of_not_lt (by
                rw [pushState_depth]
                have := hinv.depthLe
                omega)]
        | some h =>
            have hlt : h < gs.depth := hinv.headsBound b h hh
            rw [Option.getD_some]
            rw [chain_some (g := gs) (b := b) (j := h) hh, ← hidx]
            exact chainAux_push_frame hinv (by rw [pushState_depth, hidx])
              (fun j hj => pushState_links_ne (by omega)) (f := idx) (j := h) hlt

/-- A push leaves every other bucket's chain alone. -/
theorem pushState_chain_other {gs : GuardState} (hinv : GuardInv gs) {key b idx prev : Nat}
    (hidx : idx = gs.depth) {c : Nat} (hc : c ≠ b) :
    (pushState gs idx key b prev).chain c = gs.chain c := by
  cases hh : gs.heads c with
  | none =>
      rw [chain_none hh, chain_none (by rw [pushState_heads_ne hc]; exact hh)]
  | some h =>
      have hlt : h < gs.depth := hinv.headsBound c h hh
      rw [chain_some (g := gs) (b := c) (j := h) hh,
        chain_some (g := pushState gs idx key b prev) (b := c) (j := h)
          (by rw [pushState_heads_ne hc]; exact hh)]
      rw [pushState_depth,
        chainAux_push_frame (gs := gs) (g' := pushState gs idx key b prev) hinv
          (by rw [pushState_depth, hidx])
          (fun j hj => pushState_links_ne (by omega)) (f := idx + 1) (j := h) hlt,
        ← hidx]
      exact chainAux_sat hinv hlt (by omega) (by omega)

/-- **Push preserves the invariant.** -/
theorem pushState_inv {gs : GuardState} (hinv : GuardInv gs) {key b idx prev : Nat}
    (hb : b = bucketOf key) (hidx : idx = gs.depth) (hdepth : gs.depth < 1024)
    (hprev : prev = (gs.heads b).getD 65535) (hfresh : ¬ gs.inStack key) :
    GuardInv (pushState gs idx key b prev) := by
  have hprev_lt : prev = 65535 ∨ prev < gs.depth := by
    rw [hprev]
    cases hh : gs.heads b with
    | none => exact Or.inl rfl
    | some h => exact Or.inr (hinv.headsBound b h hh)
  have hprev65536 : prev < 65536 := by omega
  have hprev_mod : prev % 65536 = prev := Nat.mod_eq_of_lt hprev65536
  have hdepth' : (pushState gs idx key b prev).depth = idx + 1 := rfl
  have hble : (pushState gs idx key b prev).depth ≤ 65535 := by
    rw [hdepth']
    have := hinv.depthLe
    omega
  have hchainB : (pushState gs idx key b prev).chain b = idx :: gs.chain b :=
    pushState_chain_self hinv hidx hprev (key := key)
  have hchainC : ∀ c, c ≠ b → (pushState gs idx key b prev).chain c = gs.chain c :=
    fun c hc => pushState_chain_other hinv hidx hc (key := key)
  have hheadsBound' : ∀ c j, (pushState gs idx key b prev).heads c = some j →
      j < (pushState gs idx key b prev).depth := by
    intro c j hj
    by_cases hcb : c = b
    · rw [hcb] at hj
      rw [pushState_heads_self] at hj
      injection hj with hji
      rw [hdepth', ← hji]; omega
    · rw [pushState_heads_ne hcb] at hj
      have := hinv.headsBound c j hj
      rw [hdepth']; omega
  have hlinkLt' : ∀ j, j < (pushState gs idx key b prev).depth →
      (pushState gs idx key b prev).links j % 65536 = 65535 ∨
        (pushState gs idx key b prev).links j % 65536 < j := by
    intro j hj
    by_cases hjidx : j = idx
    · subst hjidx
      rw [pushState_links_self, Nat.mul_comm b 65536, Nat.mul_add_mod, hprev_mod]
      rcases hprev_lt with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    · rw [pushState_links_ne hjidx]
      have hjlt : j < gs.depth := by rw [hdepth'] at hj; omega
      exact hinv.linkLt j hjlt
  refine ⟨?_, hheadsBound', ?_, ?_, ?_, ?_, ?_, ?_, hlinkLt', ?_⟩
  · rw [hdepth']
    omega
  · intro b1 j hj
    exact chainBound_of hlinkLt' hble hheadsBound' hj
  · intro b1 k j j' h1 h2
    exact chainDesc_of hlinkLt' hble h1 h2
  · intro b1 k j j' h1 h2
    exact chainStep_of hlinkLt' hble h1 h2
  · intro c j hj
    by_cases hcb : c = b
    · rw [hcb] at ⊢
      rw [hchainB]
      by_cases hjidx : j = idx
      · subst hjidx
        constructor
        · intro _; rw [pushState_ids_self, hb]
        · intro _; exact List.mem_cons_self ..
      · have hjlt : j < gs.depth := by rw [hdepth'] at hj; omega
        constructor
        · intro hmem
          have hmem' : j ∈ gs.chain b := by
            rcases List.mem_cons.mp hmem with h | h
            · exact absurd h hjidx
            · exact h
          rw [pushState_ids_ne hjidx]
          exact (hinv.chainExact b j hjlt).mp hmem'
        · intro hb'
          have hids : (pushState gs idx key b prev).ids j = gs.ids j :=
            pushState_ids_ne hjidx
          rw [hids] at hb'
          exact List.mem_cons_of_mem idx ((hinv.chainExact b j hjlt).mpr hb')
    · have hch : (pushState gs idx key b prev).chain c = gs.chain c := hchainC c hcb
      by_cases hjidx : j = idx
      · constructor
        · intro hmem
          have hmemg : j ∈ gs.chain c := hch ▸ hmem
          have := hinv.chainBound c j hmemg
          omega
        · intro hb'
          rw [hjidx, pushState_ids_self gs idx key b prev] at hb'
          exact (hcb (hb'.symm.trans hb.symm)).elim
      · have hjlt : j < gs.depth := by rw [hdepth'] at hj; omega
        constructor
        · intro hmem
          rw [pushState_ids_ne hjidx]
          exact (hinv.chainExact c j hjlt).mp (hch ▸ hmem)
        · intro hb'
          rw [pushState_ids_ne hjidx] at hb'
          exact hch.symm ▸ ((hinv.chainExact c j hjlt).mpr hb')
  · intro j hj
    by_cases hjidx : j = idx
    · rw [hjidx]
      rw [pushState_links_self, pushState_ids_self]
      have hdiv : (b * 65536 + prev) / 65536 = b := by
        rw [Nat.mul_comm b 65536,
          Nat.mul_add_div (by decide : 0 < 65536) b prev,
          Nat.div_eq_of_lt hprev65536, Nat.add_zero]
      rw [hdiv]
      exact hb
    · rw [pushState_links_ne hjidx, pushState_ids_ne hjidx]
      have hjlt : j < gs.depth := by rw [hdepth'] at hj; omega
      exact hinv.linkBucket j hjlt
  · intro j k hj hk heq
    rw [hdepth'] at hj hk
    by_cases hjidx : j = idx
    · by_cases hkidx : k = idx
      · rw [hjidx, hkidx]
      · exfalso
        have hklt : k < gs.depth := by omega
        have hk' : (pushState gs idx key b prev).ids k = gs.ids k := pushState_ids_ne hkidx
        have hidrev : (pushState gs idx key b prev).ids j = key := by
          rw [hjidx]; exact pushState_ids_self gs idx key b prev
        have hkey : gs.ids k = key := by
          rw [← hk', ← heq]
          exact hidrev
        exact hfresh (mem_stackKeys_iff.mpr ⟨k, hklt, hkey⟩)
    · by_cases hkidx : k = idx
      · exfalso
        have hjlt : j < gs.depth := by omega
        have hj' : (pushState gs idx key b prev).ids j = gs.ids j := pushState_ids_ne hjidx
        have hidrev : (pushState gs idx key b prev).ids k = key := by
          rw [hkidx]; exact pushState_ids_self gs idx key b prev
        have hkey : gs.ids j = key := by
          rw [← hj', heq]
          exact hidrev
        exact hfresh (mem_stackKeys_iff.mpr ⟨j, hjlt, hkey⟩)
      · have hjlt : j < gs.depth := by omega
        have hklt : k < gs.depth := by omega
        rw [pushState_ids_ne hjidx, pushState_ids_ne hkidx] at heq
        exact hinv.idsInj j k hjlt hklt heq
  · intro h b
    rw [hdepth'] at h
    omega

/-! ## The three push outcomes -/

/-- The push's ok shape: index, prepared state, and the record it stores. -/
theorem guardPushSource_ok_iff {g : GuardState} {key idx : Nat} {g' : GuardState} :
    guardPushSource g key = .ok (idx, g') ↔
      g.depth < 1024 ∧ guardWalk (guardPrepared g) key (bucketOf key) = .ok () ∧
      idx = (guardPrepared g).depth ∧
      g' = pushState (guardPrepared g) idx key (bucketOf key)
        (((guardPrepared g).heads (bucketOf key)).getD 65535) := by
  constructor
  · intro hok
    rw [guardPushSource] at hok
    by_cases h : 1024 ≤ g.depth
    · rw [if_pos h] at hok
      cases hok
    · rw [if_neg h] at hok
      rw [guardPushGo_eq] at hok
      cases hw : guardWalk (guardPrepared g) key (bucketOf key) with
      | error e =>
          rw [hw] at hok
          cases hok
      | ok u =>
          cases u
          rw [hw] at hok
          injection hok with hmk
          injection hmk with h1 h2
          rw [h1] at h2
          exact ⟨Nat.lt_of_not_le h, rfl, h1.symm, h2.symm⟩
  · rintro ⟨hlt, hw, hidx, hg'⟩
    rw [guardPushSource, if_neg (by omega), guardPushGo_eq, hw, ← hidx, hg']

/-- At the depth limit the push refuses before any scan. -/
theorem guardPushSource_depth {g : GuardState} {key : Nat} (h : 1024 ≤ g.depth) :
    guardPushSource g key = .error .depthExceeded := by
  rw [guardPushSource, if_pos h]

/-- The ok shape's consequences: the index is the old top, the new top is one
deeper, and the pushed key is on the stack. -/
theorem guardPushSource_ok_shape {g : GuardState} {key idx : Nat} {g' : GuardState}
    (h : guardPushSource g key = .ok (idx, g')) :
    idx = g.depth ∧ g'.depth = g.depth + 1 ∧ g'.inStack key := by
  obtain ⟨_, _, hidx, hg'⟩ := guardPushSource_ok_iff.mp h
  have hprep_depth : (guardPrepared g).depth = g.depth := guardPrepared_depth g
  refine ⟨by rw [hidx, hprep_depth], ?_, ?_⟩
  · rw [hg', pushState_depth, hidx, hprep_depth]
  · rw [hg', GuardState.inStack, GuardState.stackKeys, pushState_depth, List.mem_map]
    exact ⟨idx, mem_range_iff.mpr (by omega),
      pushState_ids_self (guardPrepared g) idx key (bucketOf key)
        (((guardPrepared g).heads (bucketOf key)).getD 65535)⟩

/-- A repeat at admissible depth is a circular reference, before any mutation. -/
theorem guardPushSource_repeat {g : GuardState} {key : Nat}
    (hinv : GuardInv g) (hdepth : g.depth < 1024) (hmem : g.inStack key) :
    guardPushSource g key = .error .circularReference := by
  by_cases h0 : g.depth = 0
  · obtain ⟨j, hj, -⟩ := mem_stackKeys_iff.mp hmem
    omega
  · have hprep : guardPrepared g = g := by rw [guardPrepared, if_neg h0]
    have hwalk : guardWalk g key (bucketOf key) = .error .circularReference :=
      (guardWalk_error_iff hinv).mpr hmem
    rw [guardPushSource, if_neg (by omega), hprep, guardPushGo_eq, hwalk]

/-- The push's error outcomes: only the depth and cycle refusals. -/
theorem guardPushSource_error_eq {g : GuardState} {key : Nat} {e : SourceError}
    (h : guardPushSource g key = .error e) :
    e = .depthExceeded ∨ e = .circularReference := by
  rw [guardPushSource] at h
  by_cases hd : 1024 ≤ g.depth
  · rw [if_pos hd] at h
    injection h with he
    exact Or.inl he.symm
  · rw [if_neg hd, guardPushGo_eq] at h
    cases hw : guardWalk (guardPrepared g) key (bucketOf key) with
    | ok u =>
        rw [hw] at h
        cases u
        cases h
    | error e' =>
        rw [hw] at h
        injection h with he
        subst he
        right
        rcases guardWalk_cases (guardPrepared g) key (bucketOf key) with hc | hc
        · rw [hc] at hw
          cases hw
        · rw [hc] at hw
          injection hw with heq
          exact heq.symm

/-- A depth refusal names a full stack. -/
theorem guardPushSource_depth_of_error {g : GuardState} {key : Nat}
    (h : guardPushSource g key = .error .depthExceeded) : 1024 ≤ g.depth := by
  rw [guardPushSource] at h
  by_cases hd : 1024 ≤ g.depth
  · exact hd
  · rw [if_neg hd, guardPushGo_eq] at h
    cases hw : guardWalk (guardPrepared g) key (bucketOf key) with
    | ok u =>
        rw [hw] at h
        cases u
        cases h
    | error e' =>
        rw [hw] at h
        injection h with he
        subst he
        rcases guardWalk_cases (guardPrepared g) key (bucketOf key) with hc | hc
        · rw [hc] at hw
          cases hw
        · rw [hc] at hw
          injection hw with hcc
          cases hcc

/-- A cycle refusal names a key on the stack. -/
theorem guardPushSource_circular_of_error {g : GuardState} (hinv : GuardInv g) {key : Nat}
    (h : guardPushSource g key = .error .circularReference) : g.inStack key := by
  rw [guardPushSource] at h
  by_cases hd : 1024 ≤ g.depth
  · rw [if_pos hd] at h
    cases h
  · rw [if_neg hd, guardPushGo_eq] at h
    by_cases h0 : g.depth = 0
    · rw [show guardPrepared g = prepareBuckets g from by rw [guardPrepared, if_pos h0]] at h
      rw [guardWalk] at h
      simp only [prepareBuckets, h0] at h
      rw [guardWalkGo_zero] at h
      cases h
    · rw [show guardPrepared g = g from by rw [guardPrepared, if_neg h0]] at h
      rcases guardWalk_cases g key (bucketOf key) with hw | hw
      · rw [hw] at h
        cases h
      · exact (guardWalk_error_iff hinv).mp hw

/-- **Fresh push**: at admissible depth, pushing a key not on the stack
succeeds, appends to the stack, and restores the invariant. -/
theorem guardPushSource_fresh {g : GuardState} {key : Nat}
    (hinv : GuardInv g) (hdepth : g.depth < 1024) (hfresh : ¬ g.inStack key) :
    ∃ idx g', guardPushSource g key = .ok (idx, g') ∧ idx = g.depth ∧
      g'.depth = g.depth + 1 ∧ g'.inStack key ∧ GuardInv g' ∧
      (∀ j, j < g.depth → g'.ids j = g.ids j) ∧
      (∀ j, j < g.depth → g'.links j = g.links j) ∧
      (∀ c, c ≠ bucketOf key → g'.heads c = g.heads c) := by
  let gs : GuardState := guardPrepared g
  have hgs_def : gs = guardPrepared g := rfl
  have hgs_depth : gs.depth = g.depth := guardPrepared_depth g
  have hgs_ids : ∀ j, gs.ids j = g.ids j := fun j => guardPrepared_ids g j
  have hgs_links : ∀ j, gs.links j = g.links j := fun j => guardPrepared_links g j
  have hgs_inv : GuardInv gs := guardPrepared_inv hinv
  have hgs_stack : gs.inStack key ↔ g.inStack key := by
    simp only [GuardState.inStack]
    rw [mem_stackKeys_iff, mem_stackKeys_iff, hgs_depth]
    constructor
    · rintro ⟨j, hj, hid⟩
      exact ⟨j, hj, by rw [← hgs_ids j]; exact hid⟩
    · rintro ⟨j, hj, hid⟩
      exact ⟨j, hj, by rw [hgs_ids j]; exact hid⟩
  have hgs_fresh : ¬ gs.inStack key := by
    rw [hgs_stack]; exact hfresh
  have hwalk : guardWalk gs key (bucketOf key) = .ok () := by
    rcases guardWalk_cases gs key (bucketOf key) with h | h
    · exact h
    · exact absurd ((guardWalk_error_iff hgs_inv).mp h) hgs_fresh
  have hprep : guardPrepared g = gs := hgs_def.symm
  have hok : guardPushSource g key = .ok (gs.depth,
      pushState gs gs.depth key (bucketOf key) (((gs.heads (bucketOf key)).getD 65535))) := by
    rw [guardPushSource, if_neg (by omega), hprep, guardPushGo_eq, hwalk]
  refine ⟨gs.depth, _, hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgs_depth]
  · rw [pushState_depth, hgs_depth]
  · rw [GuardState.inStack, GuardState.stackKeys, pushState_depth, List.mem_map]
    exact ⟨gs.depth, mem_range_iff.mpr (by omega),
      pushState_ids_self gs gs.depth key (bucketOf key) ((gs.heads (bucketOf key)).getD 65535)⟩
  · exact pushState_inv hgs_inv rfl rfl (by omega) rfl hgs_fresh (key := key)
  · intro j hj
    rw [pushState_ids_ne (by omega)]
    exact hgs_ids j
  · intro j hj
    rw [pushState_links_ne (by omega)]
    exact hgs_links j
  · intro c hc
    rw [pushState_heads_ne hc]
    by_cases h0 : g.depth = 0
    · rw [hgs_def, guardPrepared, if_pos h0]
      exact (hinv.emptyHeads h0 c).symm
    · rw [hgs_def, guardPrepared, if_neg h0]

/-! ## The pop -/

/-- **Pop**: a pop removes the top entry, restores its bucket's previous head,
and keeps the invariant. -/
theorem guardPopSource_spec {g : GuardState} (hinv : GuardInv g) :
    GuardInv (guardPopSource g) ∧ (guardPopSource g).depth = g.depth - 1 ∧
      (guardPopSource g).stackKeys = g.stackKeys.dropLast := by
  by_cases h0 : g.depth = 0
  · have hg : guardPopSource g = g := by rw [guardPopSource, if_pos h0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hg]; exact hinv
    · rw [hg, h0]
    · rw [hg]; simp only [GuardState.stackKeys, h0]; rfl
  · let d : Nat := g.depth - 1
    let link : Nat := g.links d
    let b0 : Nat := link / 65536
    let p : Nat := link % 65536
    have hd_def : d = g.depth - 1 := rfl
    have hlink_def : link = g.links d := rfl
    have hb0_def : b0 = link / 65536 := rfl
    have hp_def : p = link % 65536 := rfl
    have hd_lt : d < g.depth := by omega
    have hlink_bucket : b0 = bucketOf (g.ids d) := hinv.linkBucket d hd_lt
    have hp_cases : p = 65535 ∨ p < d := by
      have hp := hinv.linkLt d hd_lt
      rw [hp_def, hlink_def]
      exact hp
    have hpop : guardPopSource g = popState g d link := by
      rw [guardPopSource, if_neg h0]
    have hpop_depth : (popState g d link).depth = d := rfl
    have hble' : (popState g d link).depth ≤ 65535 := by
      rw [hpop_depth]
      have := hinv.depthLe
      omega
    have hmem_d : d ∈ g.chain b0 := (hinv.chainExact b0 d hd_lt).mpr hlink_bucket.symm
    have hmax_d : ∀ x ∈ g.chain b0, x ≤ d := by
      intro x hx
      have := hinv.chainBound b0 x hx
      omega
    have hheads_d : g.heads b0 = some d := chain_max_head hinv hd_lt hmem_d hmax_d
    have hchain_d : g.chain b0 = d :: chainAux g d p := by
      rw [chain_some (g := g) (b := b0) (j := d) hheads_d, chainAux_depth_succ hd_lt]
    have hheads_self : (popState g d link).heads b0 =
        (if p = 65535 then none else some p) := by
      show (if b0 = link / 65536 then
          (if link % 65536 = 65535 then none else some (link % 65536)) else g.heads b0)
        = (if p = 65535 then none else some p)
      rw [if_pos rfl]
    have hheads_other : ∀ c, c ≠ b0 → (popState g d link).heads c = g.heads c := by
      intro c hc
      show (if c = link / 65536 then _ else g.heads c) = g.heads c
      rw [if_neg hc]
    have hlinkLt' : ∀ j, j < (popState g d link).depth →
        (popState g d link).links j % 65536 = 65535 ∨
          (popState g d link).links j % 65536 < j := by
      intro j hj
      rw [hpop_depth] at hj
      exact hinv.linkLt j (by omega)
    have hchainC : ∀ c, c ≠ b0 → (popState g d link).chain c = g.chain c := by
      intro c hc
      cases hh : g.heads c with
      | none =>
          rw [chain_none hh, chain_none (by rw [hheads_other c hc]; exact hh)]
      | some h =>
          have hhlt : h < g.depth := hinv.headsBound c h hh
          have hmem_h : h ∈ g.chain c := by
            rw [chain_some (g := g) (b := c) (j := h) hh, chainAux_depth_succ hhlt]
            exact List.mem_cons_self ..
          have hne : h ≠ d := by
            intro heq
            have hb : bucketOf (g.ids d) = c := by
              rw [← heq]
              exact (hinv.chainExact c h hhlt).mp hmem_h
            exact hc (hb.symm.trans hlink_bucket.symm)
          have hhd : h < d := by omega
          rw [chain_some (g := g) (b := c) (j := h) hh,
            chain_some (g := popState g d link) (b := c) (j := h)
              (by rw [hheads_other c hc]; exact hh)]
          rw [hpop_depth,
            chainAux_pop_frame (gs := g) (g' := popState g d link)
              hd_def (fun _ _ => rfl) hinv (f := d) (j := h) hhd]
          exact chainAux_sat hinv hhlt (by omega) (by omega)
    have hchainB_none (hp : p = 65535) : (popState g d link).chain b0 = [] := by
      rw [GuardState.chain, hheads_self, if_pos hp]
    have hchainB_some (hp : p ≠ 65535) :
        (popState g d link).chain b0 = chainAux g d p := by
      rw [GuardState.chain, hheads_self, if_neg hp, hpop_depth]
      exact chainAux_pop_frame (gs := g) (g' := popState g d link)
        hd_def (fun _ _ => rfl) hinv (f := d) (hp_cases.resolve_left hp)
    have hmem_d_chain : ∀ x ∈ g.chain b0, x = d ∨ x ∈ chainAux g d p := by
      intro x hx
      rw [hchain_d] at hx
      exact List.mem_cons.mp hx
    have hheadsBound' : ∀ c j, (popState g d link).heads c = some j →
        j < (popState g d link).depth := by
      intro c j hj
      by_cases hc : c = b0
      · rw [hc] at hj
        rw [hheads_self] at hj
        by_cases hp : p = 65535
        · rw [if_pos hp] at hj
          simp at hj
        · rw [if_neg hp] at hj
          injection hj with hji
          rw [← hji, hpop_depth]
          exact hp_cases.resolve_left hp
      · rw [hheads_other c hc] at hj
        have hjlt := hinv.headsBound c j hj
        have hne : j ≠ d := by
          intro hjd
          rw [hjd] at hj
          have hmem_c : d ∈ g.chain c := by
            rw [chain_some (g := g) (b := c) (j := d) hj, chainAux_depth_succ hd_lt]
            exact List.mem_cons_self ..
          have hb : bucketOf (g.ids d) = c := (hinv.chainExact c d hd_lt).mp hmem_c
          exact hc (hb.symm.trans hlink_bucket.symm)
        rw [hpop_depth]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hpop]
      refine ⟨?_, hheadsBound', ?_, ?_, ?_, ?_, ?_, ?_, hlinkLt', ?_⟩
      · rw [hpop_depth]
        exact Nat.le_trans (by omega) hinv.depthLe
      · intro b1 j hj
        exact chainBound_of hlinkLt' hble' hheadsBound' hj
      · intro b1 k j j' h1 h2
        exact chainDesc_of hlinkLt' hble' h1 h2
      · intro b1 k j j' h1 h2
        exact chainStep_of hlinkLt' hble' h1 h2
      · intro c j hj
        by_cases hc : c = b0
        · rw [hc] at ⊢
          by_cases hp : p = 65535
          · rw [hchainB_none hp]
            constructor
            · intro h; exact absurd h (List.not_mem_nil)
            · intro hb'
              have hmemg : j ∈ g.chain b0 :=
                (hinv.chainExact b0 j (by omega)).mpr hb'
              rcases hmem_d_chain j hmemg with heq | htail
              · omega
              · rw [hp] at htail
                rw [chainAux_eq_nil_of_not_lt (by have := hinv.depthLe; omega)] at htail
                exact absurd htail (List.not_mem_nil)
          · rw [hchainB_some hp]
            constructor
            · intro hmem
              exact (hinv.chainExact b0 j (by omega)).mp (by
                rw [hchain_d]; exact List.mem_cons_of_mem d hmem)
            · intro hb'
              have hmemg : j ∈ g.chain b0 := (hinv.chainExact b0 j (by omega)).mpr hb'
              rcases hmem_d_chain j hmemg with heq | htail
              · omega
              · exact htail
        · rw [hchainC c hc] at ⊢
          exact hinv.chainExact c j (by omega)
      · intro j hj
        rw [hpop_depth] at hj
        exact hinv.linkBucket j (by omega)
      · intro j k hj hk heq
        rw [hpop_depth] at hj hk
        exact hinv.idsInj j k (by omega) (by omega) heq
      · intro hd b
        have hd0 : d = 0 := by rw [hpop_depth] at hd; exact hd
        by_cases hc : b = b0
        · rw [hc] at *
          rw [hheads_self]
          have hp : p = 65535 := by
            rcases hp_cases with h | h
            · exact h
            · omega
          rw [if_pos hp]
        · rw [hheads_other b hc]
          cases hh : g.heads b with
          | none => rfl
          | some j =>
              exfalso
              have hjlt : j < g.depth := hinv.headsBound b j hh
              have hjeq : j = d := by omega
              rw [hjeq] at hh
              have hmem : d ∈ g.chain b := by
                rw [chain_some (g := g) (b := b) (j := d) hh, chainAux_depth_succ hd_lt]
                exact List.mem_cons_self ..
              have hbeq : b = b0 := by
                rw [← (hinv.chainExact b d hd_lt).mp hmem, hlink_bucket]
              exact hc hbeq
    · rw [hpop, hpop_depth, hd_def]
    · rw [hpop]
      simp only [GuardState.stackKeys]
      rw [hpop_depth]
      have hdepth_eq : g.depth = d + 1 := by omega
      rw [hdepth_eq, List.range_succ, List.map_append, List.map_singleton,
        List.dropLast_concat]
      rfl

/-! ## The headline refinement -/

/-- The model's push outcome: depth first, then the cycle scan. -/
def guardPushModel (x : GuardState × Nat) : Except DumpsError Nat :=
  if 1024 ≤ x.1.depth then .error .depthExceeded
  else if x.1.inStack x.2 then .error .circularReference
  else .ok x.1.depth

def guardProc : SourceProc (GuardState × Nat) (Nat × GuardState) where
  sourceText := guardPushSourceText
  sourceSha256 := guardPushSha256
  pre := fun _ x => GuardInv x.1
  run := fun m x =>
    match guardPushSource x.1 x.2 with
    | .ok (idx, g') => .ok (idx, g') m
    | .error e => .error e m

theorem guardProc_run_eq (m : Mem) (x : GuardState × Nat) :
    guardProc.run m x =
      match guardPushSource x.1 x.2 with
      | .ok (idx, g') => SourceOutcome.ok (idx, g') m
      | .error e => SourceOutcome.error e m := rfl

/-- The guard's memory post: the memory is untouched, and the state is either
unchanged at the old top or deepened with the key on the stack. -/
def guardPost (m : Mem) (x : GuardState × Nat) (y : Nat × GuardState) (m' : Mem) : Prop :=
  m' = m ∧
    ((y.2 = x.1 ∧ y.1 = x.1.depth) ∨
     (y.2.depth = x.1.depth + 1 ∧ y.2.inStack x.2))

theorem guardPush_refines : Refines guardProc guardPushModel
    (fun y _ d => y.1 = d) guardPost := by
  refine ⟨?_, ?_, ?_⟩
  · intro m x hm hpre y m' hrun
    rcases x with ⟨g, key⟩
    have hpre' : GuardInv g := hpre
    rw [guardProc_run_eq] at hrun
    cases hs : guardPushSource g key with
    | ok r =>
        rcases r with ⟨idx, g'⟩
        rw [hs] at hrun
        injection hrun with hy hm'
        cases hy
        subst hm'
        obtain ⟨hidx, hdepth', hinstack⟩ := guardPushSource_ok_shape hs
        have hnotdepth : ¬ 1024 ≤ g.depth := fun h => by
          rw [guardPushSource_depth h] at hs
          cases hs
        have hnotmem : ¬ g.inStack key := fun hmem => by
          rw [guardPushSource_repeat hpre' (by omega) hmem] at hs
          cases hs
        refine ⟨g.depth, ?_, ?_, hm, ?_⟩
        · rw [guardPushModel, if_neg hnotdepth, if_neg hnotmem]
        · exact hidx
        · exact ⟨rfl, Or.inr ⟨hdepth', hinstack⟩⟩
    | error e =>
        rw [hs] at hrun
        cases hrun
  · intro m x hm hpre e m' herr
    rcases x with ⟨g, key⟩
    have hpre' : GuardInv g := hpre
    rw [guardProc_run_eq] at herr
    cases hs : guardPushSource g key with
    | ok r =>
        rw [hs] at herr
        cases herr
    | error e' =>
        rw [hs] at herr
        injection herr with hee hm'
        subst hee
        subst hm'
        rcases guardPushSource_error_eq hs with he | he
        · subst he
          exact ⟨.depthExceeded, rfl,
            (by rw [guardPushModel, if_pos (guardPushSource_depth_of_error hs)]), hm⟩
        · subst he
          have hd : ¬ 1024 ≤ g.depth := fun hd => by
            rw [guardPushSource_depth hd] at hs
            cases hs
          have hmem := guardPushSource_circular_of_error hpre' hs
          exact ⟨.circularReference, rfl,
            (by rw [guardPushModel, if_neg hd, if_pos hmem]), hm⟩
  · intro m x hm hpre f m' hfault
    rcases x with ⟨g, key⟩
    rw [guardProc_run_eq] at hfault
    cases hs : guardPushSource g key with
    | ok r =>
        rw [hs] at hfault
        cases hfault
    | error e =>
        rw [hs] at hfault
        cases hfault

theorem guardProc_pinned : guardProc.Pinned guardPushSourceText guardPushSha256 :=
  ⟨rfl, rfl⟩

theorem guardPush_refines_pinned :
    RefinesWithPin guardProc guardPushSourceText guardPushSha256 guardPushModel
      (fun y _ d => y.1 = d) guardPost :=
  { toRefines := guardPush_refines, pinned := guardProc_pinned }

/-! ## Agreement with the abstract `GuardView` contract -/

/-- The push outcome classified into the abstract guard's error vocabulary. -/
def pushClass : Except SourceError (Nat × GuardState) → Except GuardPushError Unit
  | .ok _ => .ok ()
  | .error .depthExceeded => .error .depthExceeded
  | .error _ => .error .circularReference

theorem guardPushSource_class_eq_guardView {g : GuardState} {v : GuardView} {key : Nat}
    (hinv : GuardInv g) (hkeys : v.openKeys = g.stackKeys) :
    pushClass (guardPushSource g key) = (guardPush v key).map (fun _ => ()) := by
  have hvdepth : v.depth = g.depth := by
    rw [GuardView.depth, hkeys, GuardState.stackKeys, List.length_map, List.length_range]
  by_cases hd : 1024 ≤ g.depth
  · rw [guardPushSource_depth hd]
    have hd' : v.depth ≥ 1024 := by rw [hvdepth]; exact hd
    rw [guardPush, if_pos hd']
    rfl
  · by_cases hmem : g.inStack key
    · have hmv : key ∈ v.openKeys := by rw [hkeys]; exact hmem
      rw [guardPushSource_repeat hinv (by omega) hmem]
      rw [guardPush, if_neg (by rw [hvdepth]; omega), if_pos hmv]
      rfl
    · obtain ⟨idx, g', hok, -⟩ := guardPushSource_fresh hinv (by omega) hmem
      rw [hok]
      rw [guardPush, if_neg (by rw [hvdepth]; omega), if_neg (by rw [hkeys]; exact hmem)]
      rfl

/-! ## Non-vacuity -/

/-- The empty guard satisfies the invariant. -/
theorem guardState_empty_inv : GuardInv GuardState.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [GuardState.empty]
  · intro b j hj
    simp [GuardState.empty] at hj
  · intro b j hj
    rw [chain_none (g := GuardState.empty) (b := b) rfl] at hj
    simp at hj
  · intro b k j j' h1 h2
    rw [chain_none (g := GuardState.empty) (b := b) rfl] at h1
    simp at h1
  · intro b k j j' h1 h2
    rw [chain_none (g := GuardState.empty) (b := b) rfl] at h1
    simp at h1
  · intro b j hj
    simp [GuardState.empty] at hj
  · intro j hj
    simp [GuardState.empty] at hj
  · intro j k hj hk
    simp [GuardState.empty] at hj
  · intro j hj
    simp [GuardState.empty] at hj
  · intro _ b
    rfl

/-- The reference push/pop trajectory keeps the strengthened invariant. -/
theorem witness_guard_push_pop :
    ∃ idx g', guardPushSource GuardState.empty 7 = .ok (idx, g') ∧
      GuardInv g' ∧ GuardInv (guardPopSource g') := by
  have hinv : GuardInv GuardState.empty := guardState_empty_inv
  have hdepth : GuardState.empty.depth < 1024 := by simp [GuardState.empty]
  have hfresh : ¬ GuardState.empty.inStack 7 := by
    rw [GuardState.inStack, GuardState.stackKeys]
    simp [GuardState.empty]
  obtain ⟨idx, g', hok, -, -, -, hginv, -, -, -⟩ :=
    guardPushSource_fresh hinv hdepth hfresh
  exact ⟨idx, g', hok, hginv, (guardPopSource_spec hginv).1⟩

/-! ## Axiom census -/

#print axioms bucketOf_lt
#print axioms prepareBuckets_spec
#print axioms packedLink_unpack
#print axioms guardWalk_error_iff
#print axioms guardPushSource_depth
#print axioms guardPushSource_repeat
#print axioms guardPushSource_fresh
#print axioms guardPopSource_spec
#print axioms guardPush_refines
#print axioms guardPush_refines_pinned
#print axioms guardPushSource_class_eq_guardView
#print axioms guardState_empty_inv
#print axioms witness_guard_push_pop
#print axioms mem_range_iff
#print axioms mem_stackKeys_iff
#print axioms chain_none
#print axioms chain_some
#print axioms walkN_succ
#print axioms chainAux_succ
#print axioms chainAux_eq_walkN
#print axioms walkN_nil_of_not_lt
#print axioms walkN_mem_lt
#print axioms walkN_bound_congr
#print axioms walkN_sat
#print axioms walkN_sat_of_le
#print axioms chainAux_eq_nil_of_not_lt
#print axioms chainAux_cons_at
#print axioms chainAux_depth_succ
#print axioms chainAux_mem_lt_of_lt
#print axioms chainAux_mem_lt_of_links
#print axioms chainAux_desc_step
#print axioms chainBound_of
#print axioms chainDesc_of
#print axioms chainStep_of
#print axioms chainAux_sat
#print axioms pushState_ids_self
#print axioms pushState_ids_ne
#print axioms pushState_links_self
#print axioms pushState_links_ne
#print axioms pushState_heads_self
#print axioms pushState_heads_ne
#print axioms pushState_depth
#print axioms guardWalkGo_zero
#print axioms guardWalkGo_succ
#print axioms guardWalkGo_ok_of_not_lt
#print axioms guardPushGo_eq
#print axioms guardPrepared_depth
#print axioms guardPrepared_ids
#print axioms guardPrepared_links
#print axioms guardPrepared_inv
#print axioms guardWalkGo_cases
#print axioms guardWalk_cases
#print axioms guardWalkGo_error_iff
#print axioms chainAux_push_frame
#print axioms chainAux_pop_frame
#print axioms chain_max_head
#print axioms pushState_chain_self
#print axioms pushState_chain_other
#print axioms pushState_inv
#print axioms guardPushSource_ok_iff
#print axioms guardPushSource_ok_shape
#print axioms guardPushSource_error_eq
#print axioms guardPushSource_depth_of_error
#print axioms guardPushSource_circular_of_error
#print axioms guardProc_run_eq
#print axioms guardProc_pinned

end Zjson.Theory.ZigSubset.Encoder
