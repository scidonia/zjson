/-
The first substantive N3 source-refinement proof: the shipped escape table,
`needsEscape`, and `writeEscape` (`python/src/zigolean_dumps.zig:933-954`,
`1278-1280`, `841-845`, with `storeWord` at `1102-1104`) against D1's
`Zjson.Python.Dumps.escapeByte` and the M1 memory model.

The source slice is pinned by its exact text and SHA-256 (`hex` `:933`, table
`:940-954`, `writeEscape` `:841-845`, `storeWord` `:1102-1104`, `needsEscape`
`:1278-1280`); the transcription below is by inspection because the
repository's surface parser/denotation does not cover the encoder's labeled
comptime block, global table, aligned pointer cast, `@as`, `&`, or helper call.
What is proved:

* `escape_table_spec`: the 256-row table's row lengths and special bytes agree
  with D1's `escapeByte` for every `UInt8`; clean bytes have an all-zero row
  and D1 copies them raw.
* `writeEscape_source_refines`: from any M1-well-formed memory, an 8-byte
  writable view of the byte pointer `p`, and a byte that `needsEscape`
  (`needsEscapeSrc b = true`), the source `writeEscape` succeeds, preserves
  `Mem.WF`, changes only `[p.offset, p.offset+8)`, preserves every other
  allocation and all ownership/refcount/borrow fields, and writes the table
  row's first eight bytes (the escaped prefix is the D1 escape bytes and the
  remaining bytes are initialized scratch inside the caller's 8-byte room
  reservation).
* `writeEscape_refines`: the refinement relation instance of `Encoder.Relation`.
* Concrete witnesses and a 7-byte negative control.
-/
import Zjson.Theory.ZigSubset.Encoder.Relation
import Zjson.JsonCodec.Encode

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

namespace Zjson.Theory.ZigSubset.Encoder

open Zjson.Python.Dumps
open LeanLLVM.JSON
open ByteString
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Pinned source text -/

/-- Exact text of `writeEscape` (`python/src/zigolean_dumps.zig:841-845`),
sha256 `e8335e79…ebcb16`. -/
def writeEscapeSourceText : String :=
  "    inline fn writeEscape(p: [*]u8, b: u8) usize {\n" ++
  "        const row = &escape_table[b];\n" ++
  "        storeWord(p, @as(*align(1) const u64, @ptrCast(row)).*);\n" ++
  "        return row[7];\n" ++
  "    }\n"

/-! ## The source escape table -/

/-- The shipped table's row for a byte, transcribed with the same branch order
as the comptime initializer followed by its quote/backslash/short-escape
overrides. -/
def sourceEscapeRow (b : UInt8) : List UInt8 :=
  if b = 0x22 then [0x5C, 0x22, 0, 0, 0, 0, 0, 2]
  else if b = 0x5C then [0x5C, 0x5C, 0, 0, 0, 0, 0, 2]
  else if b = 0x08 then [0x5C, 0x62, 0, 0, 0, 0, 0, 2]
  else if b = 0x09 then [0x5C, 0x74, 0, 0, 0, 0, 0, 2]
  else if b = 0x0A then [0x5C, 0x6E, 0, 0, 0, 0, 0, 2]
  else if b = 0x0C then [0x5C, 0x66, 0, 0, 0, 0, 0, 2]
  else if b = 0x0D then [0x5C, 0x72, 0, 0, 0, 0, 0, 2]
  else if b < 0x20 then
    let n := b.toNat
    [0x5C, 0x75, 0x30, 0x30,
     JsonCodec.hexDigit (n / 16), JsonCodec.hexDigit (n % 16), 0, 6]
  else [0, 0, 0, 0, 0, 0, 0, 0]

/-- The length byte of a table row. -/
def rowLen (b : UInt8) : Nat := ((sourceEscapeRow b).getD 7 0).toNat

/-- The source `needsEscape` selection: the table's last byte is nonzero. -/
def needsEscapeSrc (b : UInt8) : Bool := (rowLen b != 0)

/-- The row's escaped prefix. -/
def rowPrefix (b : UInt8) : List UInt8 := (sourceEscapeRow b).take (rowLen b)

/-- Little-endian packing of a row into the `usize` word `storeWord` writes
(tables are little-endian on the pinned x86-64 target; the low byte is row 0). -/
def littleWord : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * littleWord xs

def rowWord (b : UInt8) : Nat := littleWord (sourceEscapeRow b)

private def escapeRowSpec (b : UInt8) : Prop :=
  (sourceEscapeRow b).length = 8 ∧
  (if rowLen b = 0 then
    sourceEscapeRow b = List.replicate 8 (0 : UInt8) ∧
    (Zjson.Python.Dumps.escapeByte b).data.toList = [b]
  else
    rowPrefix b = (Zjson.Python.Dumps.escapeByte b).data.toList ∧
    rowLen b = (Zjson.Python.Dumps.escapeByte b).data.toList.length)

private def rowCheck (b : UInt8) : Bool :=
  (sourceEscapeRow b).length == 8 &&
    (if rowLen b = 0 then
      (sourceEscapeRow b == List.replicate 8 (0 : UInt8)) &&
        ((Zjson.Python.Dumps.escapeByte b).data.toList == [b])
    else
      (rowPrefix b == (Zjson.Python.Dumps.escapeByte b).data.toList) &&
        (rowLen b == (Zjson.Python.Dumps.escapeByte b).data.toList.length))

private def escapeTableCheck : Bool :=
  (List.range 256).all (fun i => rowCheck (UInt8.ofNat i))

private theorem escapeTableCheck_true : escapeTableCheck = true := by
  decide

private theorem rowCheck_iff (b : UInt8) : rowCheck b = true ↔ escapeRowSpec b := by
  unfold rowCheck escapeRowSpec
  by_cases hz : rowLen b = 0
  · simp [hz, Bool.and_eq_true, beq_iff_eq]
  · simp [hz, Bool.and_eq_true, beq_iff_eq]

private theorem escapeRowSpec_of (b : UInt8) : escapeRowSpec b := by
  have hmem : b.toNat ∈ List.range 256 :=
    List.mem_range.mpr (by simpa using b.toNat_lt)
  have h := List.all_eq_true.mp escapeTableCheck_true b.toNat hmem
  have hb : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [hb] at h
  exact (rowCheck_iff b).mp h

/-- Every byte's shipped table row has length 8; when the length byte is
nonzero, the row prefix is exactly D1's `escapeByte` bytes and has its length;
when it is zero, the row is all zero and D1 copies the byte raw. -/
theorem escape_table_spec (b : UInt8) :
    (sourceEscapeRow b).length = 8 ∧
    rowLen b = ((sourceEscapeRow b).getD 7 0).toNat ∧
    (needsEscapeSrc b = true →
      rowLen b = (Zjson.Python.Dumps.escapeByte b).data.toList.length ∧
      rowPrefix b = (Zjson.Python.Dumps.escapeByte b).data.toList) ∧
    (needsEscapeSrc b = false →
      sourceEscapeRow b = List.replicate 8 (0 : UInt8) ∧
      Zjson.Python.Dumps.escapeByte b = ByteString.literal [b]) := by
  have hs := escapeRowSpec_of b
  refine ⟨hs.1, rfl, ?_, ?_⟩
  · intro h
    have hne : rowLen b ≠ 0 := by
      simpa [needsEscapeSrc] using h
    unfold escapeRowSpec at hs
    rw [ite_eq_right (show ¬ rowLen b = 0 from hne)] at hs
    exact ⟨hs.2.2, hs.2.1⟩
  · intro h
    have hz : rowLen b = 0 := by
      cases hrow : rowLen b with
      | zero => rfl
      | succ n =>
          exfalso
          simp [needsEscapeSrc, hrow] at h
    unfold escapeRowSpec at hs
    rw [ite_eq_left hz] at hs
    refine ⟨hs.2.1, ?_⟩
    apply ByteString.eq_of_data_toList_eq
    simpa [ByteString.data_toList_literal] using hs.2.2

/-! ## Little-endian word bytes -/

theorem littleWord_lt (l : List UInt8) : littleWord l < 256 ^ l.length := by
  induction l with
  | nil => simp [littleWord]
  | cons b bs ih =>
      simp only [littleWord, List.length_cons]
      have hb : b.toNat < 256 := by simpa using b.toNat_lt
      have h1 : b.toNat + 256 * littleWord bs < 256 * (littleWord bs + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (256 * littleWord bs) 256]
        exact Nat.add_lt_add_right hb (256 * littleWord bs)
      have h2 : 256 * (littleWord bs + 1) ≤ 256 * 256 ^ bs.length :=
        Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt ih)
      have h3 : 256 * 256 ^ bs.length = 256 ^ (bs.length + 1) :=
        Nat.mul_comm 256 (256 ^ bs.length) ▸ (Nat.pow_succ 256 bs.length).symm
      have h4 : 256 * (littleWord bs + 1) ≤ 256 ^ (bs.length + 1) := by
        rw [← h3]; exact h2
      exact Nat.lt_of_lt_of_le h1 h4

theorem littleWord_byte (l : List UInt8) {k : Nat} (hk : k < l.length) :
    (littleWord l / 256 ^ k) % 256 = (l.getD k 0).toNat := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
      cases k with
      | zero =>
          simp only [littleWord, List.getD_cons_zero, Nat.pow_zero, Nat.div_one]
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by simpa using b.toNat_lt)
      | succ k =>
          have hk' : k < bs.length := by simpa using hk
          have hstep : (b.toNat + 256 * littleWord bs) / 256 = littleWord bs := by
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 256)]
            rw [Nat.div_eq_of_lt (by simpa using b.toNat_lt)]
            simp
          have hdiv : (b.toNat + 256 * littleWord bs) / 256 ^ (k + 1) =
              littleWord bs / 256 ^ k := by
            rw [show 256 ^ (k + 1) = 256 * 256 ^ k by
              rw [Nat.pow_succ, Nat.mul_comm]]
            rw [← Nat.div_div_eq_div_mul]
            rw [hstep]
          simp only [littleWord, List.getD_cons_succ]
          rw [hdiv]
          exact ih hk'

/-- The byte at offset `k` of a packed row word, for `k < 8`. -/
private theorem uint8_ofNat_eq_iff_mod (a : Nat) (b : UInt8) :
    UInt8.ofNat a = b ↔ a % 256 = b.toNat := by
  have h := UInt8.ofNat_eq_iff_mod_eq_toNat a b
  simpa using h

theorem rowWord_byte (b : UInt8) (hrow : (sourceEscapeRow b).length = 8)
    {k : Nat} (hk : k < 8) :
    UInt8.ofNat (Nat.shiftRight (rowWord b) (8 * k)) =
      (sourceEscapeRow b).getD k 0 := by
  have hklen : k < (sourceEscapeRow b).length := by omega
  have hshift : Nat.shiftRight (rowWord b) (8 * k) =
      (rowWord b) / 256 ^ k := by
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
    have hp : (2 : Nat) ^ (8 * k) = 256 ^ k := by
      rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]
    rw [hp]
  rw [hshift, uint8_ofNat_eq_iff_mod]
  unfold rowWord
  exact littleWord_byte (sourceEscapeRow b) hklen

/-! ## Source `writeEscape` over M1 -/

/-- An 8-byte view of a byte pointer: same provenance and offset, width 8. -/
def wordPtr (p : Ptr) : Ptr := { p with width := 8 }

/-- The source-level run of `writeEscape`: a single 8-byte store of the table
row, returning the length byte. -/
def sourceWriteEscape (m : Mem) (x : Ptr × UInt8) : SourceOutcome Nat :=
  match (wordPtr x.1).store? m 0 (rowWord x.2) with
  | .ok m' => .ok (rowLen x.2) m'
  | .error f => .fault f m

/-- The source `writeEscape` precondition: `p` is a non-borrowed byte pointer
whose 8-byte view is writable at element 0, and the byte needs an escape. -/
def writeEscapePre (m : Mem) (x : Ptr × UInt8) : Prop :=
  x.1.width = 1 ∧ x.1.borrowed = false ∧
    (wordPtr x.1).Writable m 0 ∧ needsEscapeSrc x.2 = true

/-- The written row: the eight bytes at `p.offset` are the row and are
initialized. -/
def WrittenRow (m m' : Mem) (p : Ptr) (row : List UInt8) : Prop :=
  ∃ c c', m.cells p.prov.id = some c ∧ m'.cells p.prov.id = some c' ∧
    ∀ k, k < 8 → c'.bytes (p.offset + k) = row.getD k 0 ∧
      c'.init (p.offset + k) = true

private theorem packedRow_byte {row : List UInt8} (hrow : row.length = 8) {k : Nat}
    (hk : k < 8) :
    UInt8.ofNat (Nat.shiftRight (littleWord row) (8 * k)) = row.getD k 0 := by
  have hklen : k < row.length := by omega
  have hshift : Nat.shiftRight (littleWord row) (8 * k) =
      littleWord row / 256 ^ k := by
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
    have hp : (2 : Nat) ^ (8 * k) = 256 ^ k := by
      rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]
    rw [hp]
  rw [hshift, uint8_ofNat_eq_iff_mod]
  exact littleWord_byte row hklen

private theorem writtenRow_of_store {m m' : Mem} {p : Ptr} {row : List UInt8}
    (hrow : row.length = 8)
    (hstore : (wordPtr p).store? m 0 (littleWord row) = .ok m') :
    WrittenRow m m' p row := by
  obtain ⟨c, hcell, _, hgen, hbnd, hm'eq⟩ := Ptr.store?_ok_shape hstore
  have hcellp : m.cells p.prov.id = some c := by simpa [wordPtr] using hcell
  have hm' : m' = m.setCell p.prov.id (c.writeBytes p.offset (littleWord row) 8) := by
    simpa [wordPtr, Nat.zero_mul, Nat.add_zero] using hm'eq
  refine ⟨c, c.writeBytes p.offset (littleWord row) 8, hcellp, ?_, ?_⟩
  · rw [hm']; simp [Mem.setCell]
  · intro k hk
    have h1 : p.offset + k < p.offset + 8 := by omega
    have h2 : p.offset ≤ p.offset + k := by omega
    constructor
    · simp only [Cell.writeBytes, h1, h2, and_self, ite_true, Nat.add_sub_cancel_left]
      exact packedRow_byte hrow hk
    · simp [Cell.writeBytes, h1, h2]

/-- The memory frame of a single 8-byte row store. -/
private theorem frame_of_store {m m' : Mem} {p : Ptr} {row : List UInt8}
    (hstore : (wordPtr p).store? m 0 (littleWord row) = .ok m') :
    Frame m m' p.prov.id p.offset 8 := by
  obtain ⟨c, hcell, _, hgen, hbnd, hm'eq⟩ := Ptr.store?_ok_shape hstore
  have hcellp : m.cells p.prov.id = some c := by simpa [wordPtr] using hcell
  have hm' : m' = m.setCell p.prov.id (c.writeBytes p.offset (littleWord row) 8) := by
    simpa [wordPtr, Nat.zero_mul, Nat.add_zero] using hm'eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hm']; simp [Mem.setCell, hj]
  · rw [hm']; rfl
  · rw [hm']; rfl
  · rw [hm']; rfl
  · intro c1 c2 hc1 hc2
    have hc1eq : c1 = c := by
      rw [hc1] at hcellp
      exact Option.some.inj hcellp
    have hc2eq : c2 = c.writeBytes p.offset (littleWord row) 8 := by
      rw [hm'] at hc2
      simp only [Mem.setCell, ite_true] at hc2
      exact (Option.some.inj hc2).symm
    subst hc1eq
    subst hc2eq
    simp [Cell.writeBytes]
  · intro c1 c2 j hc1 hc2 hnot
    have hc1eq : c1 = c := by
      rw [hc1] at hcellp
      exact Option.some.inj hcellp
    have hc2eq : c2 = c.writeBytes p.offset (littleWord row) 8 := by
      rw [hm'] at hc2
      simp only [Mem.setCell, ite_true] at hc2
      exact (Option.some.inj hc2).symm
    subst hc1eq
    subst hc2eq
    simp only [Cell.writeBytes]
    rw [ite_eq_right]
    intro hmem
    exact hnot ⟨hmem.2, hmem.1⟩
  · intro c1 c2 j hc1 hc2 hnot
    have hc1eq : c1 = c := by
      rw [hc1] at hcellp
      exact Option.some.inj hcellp
    have hc2eq : c2 = c.writeBytes p.offset (littleWord row) 8 := by
      rw [hm'] at hc2
      simp only [Mem.setCell, ite_true] at hc2
      exact (Option.some.inj hc2).symm
    subst hc1eq
    subst hc2eq
    simp only [Cell.writeBytes]
    rw [ite_eq_right]
    intro hmem
    exact hnot ⟨hmem.2, hmem.1⟩

/-- The first substantive source refinement: `writeEscape` in the shipped
encoder refines D1's `escapeByte` output prefix and is memory-safe under M1. -/
theorem writeEscape_source_refines
    (m : Mem) (p : Ptr) (b : UInt8)
    (hm : m.WF) (hpw : p.width = 1) (hpb : p.borrowed = false)
    (hs : needsEscapeSrc b = true)
    (hw : (wordPtr p).Writable m 0) :
    ∃ m',
      sourceWriteEscape m (p, b) = .ok (rowLen b) m' ∧
      m'.WF ∧ Frame m m' p.prov.id p.offset 8 ∧
      OwnershipPreserved m m' ∧ WrittenRow m m' p (sourceEscapeRow b) ∧
      rowPrefix b = (Zjson.Python.Dumps.escapeByte b).data.toList ∧
      rowLen b = (Zjson.Python.Dumps.escapeByte b).data.toList.length := by
  obtain ⟨m', hstore⟩ := Ptr.writable_store hw
  have hsrc : sourceWriteEscape m (p, b) = .ok (rowLen b) m' := by
    unfold sourceWriteEscape
    rw [hstore]
  have hwf' : m'.WF := Ptr.store_wf hm hstore
  have hframe : Frame m m' p.prov.id p.offset 8 := frame_of_store hstore
  have hown : OwnershipPreserved m m' := ownershipPreserved_of_frame hframe
  have hrowlen := (escape_table_spec b).1
  have hwritten : WrittenRow m m' p (sourceEscapeRow b) := by
    exact writtenRow_of_store hrowlen hstore
  obtain ⟨hlen, hpref⟩ := (escape_table_spec b).2.2.1 hs
  exact ⟨m', hsrc, hwf', hframe, hown, hwritten, hpref, hlen⟩

/-! ## The `Refines` instance -/

def escapeProc : SourceProc (Ptr × UInt8) ((Ptr × UInt8) × Nat) where
  sourceText := writeEscapeSourceText
  sourceSha256 := "e8335e79b01eb3e988ae91c8aaabb8bd38f81392533b941ce440255347ebcb16"
  pre := writeEscapePre
  run := fun m x =>
    match sourceWriteEscape m x with
    | .ok len m' => .ok (x, len) m'
    | .error e m' => .error e m'
    | .fault f m' => .fault f m'

private theorem escapeProc_run_eq (m : Mem) (x : Ptr × UInt8) :
    escapeProc.run m x =
      match sourceWriteEscape m x with
      | .ok len m' => .ok (x, len) m'
      | .error e m' => .error e m'
      | .fault f m' => .fault f m' := rfl

def escapeModel (x : Ptr × UInt8) : Except DumpsError Bytes :=
  .ok (Zjson.Python.Dumps.escapeByte x.2)

def escapeObs (y : (Ptr × UInt8) × Nat) (_m' : Mem) (d : Bytes) : Prop :=
  d = Zjson.Python.Dumps.escapeByte y.1.2 ∧
    y.2 = rowLen y.1.2 ∧
    rowPrefix y.1.2 = d.data.toList ∧
    y.2 = d.data.toList.length

def escapePost (m : Mem) (x : Ptr × UInt8) (y : (Ptr × UInt8) × Nat)
    (m' : Mem) : Prop :=
  y.1 = x ∧
    Frame m m' x.1.prov.id x.1.offset 8 ∧
    OwnershipPreserved m m' ∧
    WrittenRow m m' x.1 (sourceEscapeRow x.2)

theorem writeEscape_refines :
    Refines escapeProc escapeModel escapeObs escapePost := by
  refine ⟨?_, ?_, ?_⟩
  · intro m x hm hpre y m' hrun
    rcases x with ⟨p, b⟩
    obtain ⟨m0, hok⟩ := Ptr.writable_store hpre.2.2.1
    have hsrc : sourceWriteEscape m (p, b) = .ok (rowLen b) m0 := by
      unfold sourceWriteEscape
      rw [hok]
    have hrun' : escapeProc.run m (p, b) = .ok ((p, b), rowLen b) m0 := by
      rw [escapeProc_run_eq, hsrc]
    rw [hrun'] at hrun
    injection hrun with hy hm'
    subst y
    subst m'
    have hwf' : m0.WF := Ptr.store_wf hm hok
    have hframe : Frame m m0 p.prov.id p.offset 8 := frame_of_store hok
    have hown : OwnershipPreserved m m0 := ownershipPreserved_of_frame hframe
    have hwr : WrittenRow m m0 p (sourceEscapeRow b) :=
      writtenRow_of_store (escape_table_spec b).1 hok
    obtain ⟨hlen, hpref⟩ := (escape_table_spec b).2.2.1 hpre.2.2.2
    refine ⟨Zjson.Python.Dumps.escapeByte b, rfl, ?_, hwf', ?_⟩
    · exact ⟨rfl, rfl, hpref, hlen⟩
    · exact ⟨rfl, hframe, hown, hwr⟩
  · intro m x hm hpre e m' herr
    rcases x with ⟨p, b⟩
    obtain ⟨m0, hok⟩ := Ptr.writable_store hpre.2.2.1
    have hsrc : sourceWriteEscape m (p, b) = .ok (rowLen b) m0 := by
      unfold sourceWriteEscape
      rw [hok]
    have hrun' : escapeProc.run m (p, b) = .ok ((p, b), rowLen b) m0 := by
      rw [escapeProc_run_eq, hsrc]
    rw [hrun'] at herr
    cases herr
  · intro m x hm hpre f m' hfault
    rcases x with ⟨p, b⟩
    obtain ⟨m0, hok⟩ := Ptr.writable_store hpre.2.2.1
    have hsrc : sourceWriteEscape m (p, b) = .ok (rowLen b) m0 := by
      unfold sourceWriteEscape
      rw [hok]
    have hrun' : escapeProc.run m (p, b) = .ok ((p, b), rowLen b) m0 := by
      rw [escapeProc_run_eq, hsrc]
    rw [hrun'] at hfault
    cases hfault

theorem escapeProc_pinned :
    escapeProc.Pinned writeEscapeSourceText
      "e8335e79b01eb3e988ae91c8aaabb8bd38f81392533b941ce440255347ebcb16" :=
  ⟨rfl, rfl⟩

theorem writeEscape_refines_pinned :
    RefinesWithPin escapeProc writeEscapeSourceText
      "e8335e79b01eb3e988ae91c8aaabb8bd38f81392533b941ce440255347ebcb16"
      escapeModel escapeObs escapePost :=
  { toRefines := writeEscape_refines, pinned := escapeProc_pinned }

/-! ## Non-vacuity witnesses and negative control -/

theorem witness_escape_table_values :
    sourceEscapeRow 0x22 = [0x5C, 0x22, 0, 0, 0, 0, 0, 2] ∧
    rowLen 0x22 = 2 ∧
    sourceEscapeRow 0x0B = [0x5C, 0x75, 0x30, 0x30, 0x30, 0x62, 0, 6] ∧
    rowLen 0x0B = 6 ∧
    sourceEscapeRow 0x41 = [0, 0, 0, 0, 0, 0, 0, 0] ∧
    rowLen 0x41 = 0 ∧
    (Zjson.Python.Dumps.escapeByte 0x41).data.toList = [0x41] := by
  decide

theorem witness_escape_clean_literal :
    Zjson.Python.Dumps.escapeByte 0x41 = ByteString.literal [0x41] := by
  apply ByteString.eq_of_data_toList_eq
  simpa [ByteString.data_toList_literal] using witness_escape_table_values.2.2.2.2.2.2

def escapeAlloc : Ptr × Mem := Mem.empty.alloc 16 .zig
def escapePtr : Ptr := escapeAlloc.1
def escapeMem : Mem := escapeAlloc.2

private theorem escapePtr_width : escapePtr.width = 1 :=
  Mem.alloc_ptr_width Mem.empty 16 .zig

private theorem escapePtr_borrowed : escapePtr.borrowed = false :=
  Mem.alloc_ptr_not_borrowed Mem.empty 16 .zig

private theorem escapeWordPtr_writable : (wordPtr escapePtr).Writable escapeMem 0 := by
  have hconst : (wordPtr escapePtr).isConst = false := by
    simpa [escapePtr, escapeAlloc, wordPtr] using
      Mem.alloc_ptr_not_const Mem.empty 16 .zig
  obtain ⟨c, hc, hgen, hext⟩ := Mem.alloc_cell Mem.empty 16 .zig
  have hcell : escapeMem.cells (wordPtr escapePtr).prov.id = some c := by
    simpa [escapeMem, escapeAlloc, escapePtr, wordPtr] using hc
  have hgen' : c.gen = (wordPtr escapePtr).prov.gen := by
    simpa [escapeAlloc, escapePtr, wordPtr] using hgen
  have hoff : (wordPtr escapePtr).offset = 0 := by
    simpa [escapeAlloc, escapePtr, wordPtr] using
      Mem.alloc_ptr_offset Mem.empty 16 .zig
  have hwidth : (wordPtr escapePtr).width = 8 := rfl
  refine ⟨hconst, ?_⟩
  refine ⟨c, hcell, hgen', ?_⟩
  rw [hoff, hwidth, Nat.zero_mul, Nat.add_zero]
  have hext' : c.extent = 16 := hext
  omega

theorem witness_writeEscape_positive :
    ∃ m', sourceWriteEscape escapeMem (escapePtr, 0x22) = .ok 2 m' ∧
      m'.WF ∧ WrittenRow escapeMem m' escapePtr (sourceEscapeRow 0x22) ∧
      rowPrefix 0x22 = (Zjson.Python.Dumps.escapeByte 0x22).data.toList := by
  have hm : escapeMem.WF := Mem.alloc_wf Mem.empty_WF 16 .zig
  have hspec := (escape_table_spec 0x22).2.2.1 (by decide)
  have hres := writeEscape_source_refines escapeMem escapePtr 0x22 hm
    escapePtr_width escapePtr_borrowed (by decide) escapeWordPtr_writable
  obtain ⟨m', hsrc, hwf, _, _, hwr, hpref, _⟩ := hres
  have hlen : rowLen 0x22 = 2 := by decide
  rw [hlen] at hsrc
  exact ⟨m', hsrc, hwf, hwr, hpref⟩

def shortAlloc : Ptr × Mem := Mem.empty.alloc 7 .zig
def shortPtr : Ptr := shortAlloc.1
def shortMem : Mem := shortAlloc.2

theorem witness_writeEscape_outOfBounds :
    sourceWriteEscape shortMem (shortPtr, 0x22) = .fault .outOfBounds shortMem := by
  have hconst : (wordPtr shortPtr).isConst = false := by
    simpa [shortPtr, shortAlloc, wordPtr] using
      Mem.alloc_ptr_not_const Mem.empty 7 .zig
  obtain ⟨c, hc, hgen, hext⟩ := Mem.alloc_cell Mem.empty 7 .zig
  have hcell : shortMem.cells (wordPtr shortPtr).prov.id = some c := by
    simpa [shortMem, shortAlloc, shortPtr, wordPtr] using hc
  have hgen' : c.gen = (wordPtr shortPtr).prov.gen := by
    simpa [shortMem, shortAlloc, shortPtr, wordPtr] using hgen
  have hoff : (wordPtr shortPtr).offset = 0 :=
    Mem.alloc_ptr_offset Mem.empty 7 .zig
  have hwidth : (wordPtr shortPtr).width = 8 := rfl
  have hoob : c.extent < (wordPtr shortPtr).offset + 0 * (wordPtr shortPtr).width +
      (wordPtr shortPtr).width := by
    rw [hoff, hwidth]
    have : c.extent = 7 := hext
    omega
  have hstore : (wordPtr shortPtr).store? shortMem 0 (rowWord 0x22) =
      .error .outOfBounds :=
    Ptr.store_oob hcell hgen' hconst hoob
  unfold sourceWriteEscape
  rw [hstore]

#print axioms escape_table_spec
#print axioms littleWord_lt
#print axioms littleWord_byte
#print axioms rowWord_byte
#print axioms writeEscape_source_refines
#print axioms writeEscape_refines
#print axioms escapeProc_pinned
#print axioms writeEscape_refines_pinned
#print axioms witness_escape_table_values
#print axioms witness_escape_clean_literal
#print axioms witness_writeEscape_positive
#print axioms witness_writeEscape_outOfBounds

end Zjson.Theory.ZigSubset.Encoder
