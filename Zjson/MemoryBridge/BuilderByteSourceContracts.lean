/-
Source-level byte contracts for the builder constructor wall rows
`newBigInt`, `newFloatLexeme` and `newUtf8String`.

This module connects the prerequisite models in `BuilderByteContracts`,
`BuilderLexemeContracts`, `BuilderSourceContracts` and `ConversionModel` to
the M1 `Mem`/`Ptr` byte image.  It pins the exact source slices of `cString`,
`newBigInt`, `newFloatLexeme` and `newUtf8String` by elaboration-time text
comparison, states the source-level byte contracts with fault exhaustion,
oracle-to-document-slice provenance and ownership postconditions, and
provides concrete M1-backed non-vacuity witnesses for every denotation
branch. -/
import Zjson.MemoryBridge.BuilderByteContracts
import Zjson.MemoryBridge.BuilderLexemeContracts
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.SourceSlices

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

namespace Zjson.MemoryBridge

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

/-! ## Exact source-slice pins -/

/-- The four byte-constructor source pins, checked against the exact inclusive
line texts already pinned in `BuilderLexemeContracts` and
`BuilderSourceContracts`; this module adds no `SourceSlices` entry. -/
def builderByteSourcePins : List (String × String × Nat × Nat) :=
  [ ("cString", "python/src/zigolean_dom.zig", 956, 962)
  , ("newBigInt", "python/src/zigolean_dom.zig", 1000, 1003)
  , ("newFloatLexeme", "python/src/zigolean_dom.zig", 1007, 1012)
  , ("newUtf8String", "python/src/zigolean_dom.zig", 1033, 1035)
  ]

theorem builderByteSourcePins_length : builderByteSourcePins.length = 4 := by decide

private def bytePinMatches (entry : String × String × Nat × Nat)
    (pinned : String × String × Nat × Nat × String) : Bool :=
  match entry, pinned with
  | (sym, path, s, e), (sym', path', s', e', _) =>
      sym == sym' && path == path' && s == s' && e == e'

#eval do
  let allFound := builderByteSourcePins.all (fun entry =>
    builderLexemeSourceSliceTexts.any (fun p => bytePinMatches entry p) ||
    builderSourceSliceTexts.any (fun p => bytePinMatches entry p))
  if !allFound then
    throw (IO.userError "Builder byte source pin missing from the exact pin lists")
  let hasUtf8Pin := sourceSlices.any (fun s =>
    s.path == "python/src/zigolean_dom.zig" && s.symbol == "newUtf8String" &&
      s.startLine == 1033 && s.endLine == 1035)
  if !hasUtf8Pin then
    throw (IO.userError "SourceSlices newUtf8String pin missing")
  IO.println s!"Builder byte source pins: {builderByteSourcePins.length} rows present in the exact pin lists; SourceSlices newUtf8String pin present"

/-! ## M1-induced byte oracle -/

/-- The byte oracle reading the M1 memory at the pointer `p`.  The raw scalar
argument is ignored: the oracle is parameterized by the M1 provenance `p`. -/
def memByteOracle (m : Mem) (p : Ptr) : ByteOracle :=
  { read := fun _ i => memByte m p (p.offset + i * p.width) }

/-- The M1-induced byte slice is the list of M1 bytes at the pointer offsets. -/
theorem memByteOracle_slice_eq {m : Mem} {p : Ptr} {pRaw : Int} {len : Nat} :
    (memByteOracle m p).slice pRaw len =
      (List.range len).map (fun k => memByte m p (p.offset + k * p.width)) := by
  rfl

/-! ## `newBigInt` source contract -/

/-- Source-level contract for `newBigInt`: fault exhaustion on the cString
scratch transition, M1 well-formedness and multiplicity safety, the exact
decimal parse branches over the document slice, the scratch-byte character
content and its induced oracle slice equality, and the owned post on success. -/
theorem newBigInt_source_contract {S : Singletons} {E : Env} {A : AllocOp}
    (hA : A.Admissible)
    {s t : Invocation} {m m' : Mem} {scr scr' : ScratchState}
    {inline inline' : Nat → UInt8} {doc : Ptr} {start len : Nat}
    {res : Except Fail ObjId}
    (hwf : m.WF) (hswf : scr.WF m) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hnoalias : ∀ p, scr.ptr = some p → doc.prov.id ≠ p.prov.id)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S s)
    (hden : NewBigIntByteDenotes E A s t m m' scr scr' inline inline'
      doc start len res) :
    (∀ f, cStringSource A m scr inline doc start len ≠ .fault f) ∧
      Invocation.MultiSafe S t ∧ m'.WF ∧ scr'.WF m' ∧
      ((res = .error .noMemory ∧ m' = m ∧ scr' = scr ∧ inline' = inline ∧
          t = s) ∨
       (match parseDecimalLong (cStringDocSlice m doc start len ++ [0]) with
        | .ok v =>
            ∃ slot o, res = .ok o ∧
              t = s.alloc o (.int (PyLong.ofInt v)) ∧
              t.owned = o :: s.owned ∧
              CStringContentAt m' inline' slot doc start len ∧
              (cStringByteOracle m' inline' slot).slice
                  (cStringPtrScalar slot) (len + 1) =
                cStringDocSlice m doc start len ++ [0]
        | .digitLimit =>
            ∃ slot e, res = .error .pyError ∧
              e = ⟨.value, "digit limit", none, none⟩ ∧
              t = s.raise e ∧
              CStringContentAt m' inline' slot doc start len ∧
              (cStringByteOracle m' inline' slot).slice
                  (cStringPtrScalar slot) (len + 1) =
                cStringDocSlice m doc start len ++ [0]
        | .invalid =>
            ∃ slot e, res = .error .pyError ∧
              e = ⟨.value, "invalid", none, none⟩ ∧
              t = s.raise e ∧
              CStringContentAt m' inline' slot doc start len ∧
              (cStringByteOracle m' inline' slot).slice
                  (cStringPtrScalar slot) (len + 1) =
                cStringDocSlice m doc start len ++ [0])) := by
  have hc := cStringSource_contract (A := A) (inline := inline) hA hwf hswf
    hdocW hread hnoalias hlen
  dsimp only at hc
  rcases hc with ⟨hnofault, hfailC, hokC⟩
  have hbyte := newBigInt_byte_contract (S := S) (E := E) (A := A) hA
    hwf hswf hdocW hread hnoalias hlen hs hden
  rcases hbyte with ⟨hms, hwf', hswf', hbranch⟩
  refine ⟨hnofault, hms, hwf', hswf', ?_⟩
  have hdocEq : cStringDocSlice m' doc start len =
      cStringDocSlice m doc start len := by
    have hcells : m'.cells doc.prov.id = m.cells doc.prov.id := by
      rcases hden with
        ⟨mF, sF, inlineF, hsrcF, _, hmF', _, _, _⟩ |
        ⟨slot, scr1, m1, inline1, content, hsrcO, _, _, _, _, hmO, _⟩
      · obtain ⟨hmF, _, _, _, _, _⟩ := hfailC mF sF inlineF hsrcF
        rw [hmF', hmF]
      · obtain ⟨_, _, _, _, _, hdocCells, _, _, _, _, _⟩ :=
          hokC slot scr1 m1 inline1 content hsrcO
        rw [hmO]; exact hdocCells
    unfold cStringDocSlice
    apply List.map_congr_left
    intro k hk
    simp only [List.mem_range] at hk
    unfold memByte
    rw [hcells]
  rcases hbranch with hfailBr | hparseBr
  · exact Or.inl hfailBr
  · right
    cases hp : parseDecimalLong (cStringDocSlice m doc start len ++ [0]) with
    | ok v =>
        simp only [hp] at hparseBr ⊢
        obtain ⟨slot, o, hres, ht, hC⟩ := hparseBr
        refine ⟨slot, o, hres, ht, ?_, hC, ?_⟩
        · rw [ht]; rfl
        · rw [cStringByteOracle_slice_eq (m := m') (inline := inline') (slot := slot) hC]
          exact congrArg (fun l => l ++ [0]) hdocEq
    | digitLimit =>
        simp only [hp] at hparseBr ⊢
        obtain ⟨slot, e, hres, he, ht, hC⟩ := hparseBr
        refine ⟨slot, e, hres, he, ht, hC, ?_⟩
        rw [cStringByteOracle_slice_eq (m := m') (inline := inline') (slot := slot) hC]
        exact congrArg (fun l => l ++ [0]) hdocEq
    | invalid =>
        simp only [hp] at hparseBr ⊢
        obtain ⟨slot, e, hres, he, ht, hC⟩ := hparseBr
        refine ⟨slot, e, hres, he, ht, hC, ?_⟩
        rw [cStringByteOracle_slice_eq (m := m') (inline := inline') (slot := slot) hC]
        exact congrArg (fun l => l ++ [0]) hdocEq

/-! ## `newFloatLexeme` source contract -/

/-- Source-level contract for `newFloatLexeme`: fault exhaustion, M1
well-formedness and multiplicity safety, every invalid/pre-existing-error/float
success/float failure branch tied to `floatOfDecimalBytes` over the document
slice bytes, scratch content and oracle slice equality, and the owned post. -/
theorem newFloatLexeme_source_contract {S : Singletons} {E : Env} {A : AllocOp}
    (hA : A.Admissible)
    {s t : Invocation} {m m' : Mem} {scr scr' : ScratchState}
    {inline inline' : Nat → UInt8} {doc : Ptr} {start len : Nat}
    {res : Except Fail ObjId}
    (hwf : m.WF) (hswf : scr.WF m) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hnoalias : ∀ p, scr.ptr = some p → doc.prov.id ≠ p.prov.id)
    (hlen : len + 1 ≤ maxUsize) (hs : Invocation.MultiSafe S s)
    (hden : NewFloatLexemeByteDenotes E A s t m m' scr scr' inline inline'
      doc start len res) :
    (∀ f, cStringSource A m scr inline doc start len ≠ .fault f) ∧
      Invocation.MultiSafe S t ∧ m'.WF ∧ scr'.WF m' ∧
      ((res = .error .noMemory ∧ m' = m ∧ scr' = scr ∧ inline' = inline ∧
          t = s) ∨
       (∃ slot, CStringContentAt m' inline' slot doc start len ∧
          (cStringByteOracle m' inline' slot).slice
              (cStringPtrScalar slot) (len + 1) =
            cStringDocSlice m doc start len ++ [0] ∧
          ((∃ o f, res = .ok o ∧
              floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = some f ∧
              t = s.alloc o (.float f) ∧ t.owned = o :: s.owned) ∨
           (res = .error .pyError ∧ t.owned = s.owned ∧
              ((∃ e, t = s.raise e ∧ e = ⟨.value, "invalid", none, none⟩ ∧
                  floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = none) ∨
               (∃ eD f, s.err = some eD ∧
                  floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = some f ∧
                  t = s) ∨
               (∃ eF f, t = s.raise eF ∧
                  eF = ⟨.memory, "float", none, none⟩ ∧
                  floatOfDecimalBytes (cStringDocSlice m doc start len ++ [0]) = some f)))))) := by
  have hc := cStringSource_contract (A := A) (inline := inline) hA hwf hswf
    hdocW hread hnoalias hlen
  dsimp only at hc
  rcases hc with ⟨hnofault, hfailC, hokC⟩
  have hbyte := newFloatLexeme_byte_contract (S := S) (E := E) (A := A) hA
    hwf hswf hdocW hread hnoalias hlen hs hden
  rcases hbyte with ⟨hms, hwf', hswf', hbranch⟩
  refine ⟨hnofault, hms, hwf', hswf', ?_⟩
  have hdocEq : cStringDocSlice m' doc start len =
      cStringDocSlice m doc start len := by
    have hcells : m'.cells doc.prov.id = m.cells doc.prov.id := by
      rcases hden with
        ⟨mF, sF, inlineF, hsrcF, _, hmF', _, _, _⟩ |
        ⟨slot, scr1, m1, inline1, content, hsrcO, _, _, _, _, hmO, _⟩
      · obtain ⟨hmF, _, _, _, _, _⟩ := hfailC mF sF inlineF hsrcF
        rw [hmF', hmF]
      · obtain ⟨_, _, _, _, _, hdocCells, _, _, _, _, _⟩ :=
          hokC slot scr1 m1 inline1 content hsrcO
        rw [hmO]; exact hdocCells
    unfold cStringDocSlice
    apply List.map_congr_left
    intro k hk
    simp only [List.mem_range] at hk
    unfold memByte
    rw [hcells]
  rcases hbranch with hfailBr | hokBr
  · exact Or.inl hfailBr
  · right
    rcases hokBr with ⟨slot, hC, hrest⟩
    refine ⟨slot, hC, ?_, hrest⟩
    rw [cStringByteOracle_slice_eq (m := m') (inline := inline') (slot := slot) hC]
    exact congrArg (fun l => l ++ [0]) hdocEq

/-! ## `newUtf8String` source contract -/

/-- Source-level denotation of `newUtf8String` over the M1 memory image: the
source pointer is a readable width-one const pointer, the raw scalar is the
canonical raw representation with positivity, the
length is the non-negative M1 length, the CPython byte contract runs over the
M1-induced byte oracle, and the API result maps to the Zig `Except Fail ObjId`
result. -/
def NewUtf8StringSourceDenotes (E : Env) (s t : Invocation)
    (m : Mem) (p : Ptr) (len : Nat) (res : Except Fail ObjId) : Prop :=
  m.WF ∧ p.width = 1 ∧ p.isConst = true ∧
  (∀ k, k < len → p.Readable m k) ∧
  ∃ pRaw n r,
    pRaw = ((Ptr.rawRepr p : Nat) : Int) ∧
    0 < pRaw ∧ n = (len : Int) ∧ 0 ≤ n ∧
    NewUtf8StringByteDenotes E (memByteOracle m p) s pRaw n r t ∧
    ((∃ o, r = .newRef o ∧ res = .ok o) ∨
     (r = .null ∧ res = .error .pyError))

/-- Source-level contract for `newUtf8String`: from the M1-backed denotation,
multiplicity safety is preserved; success decodes the exact M1 bytes through
`PyStr.fromUtf8List`, allocates that string, and owns it; invalid bytes raise
the decode error. -/
theorem newUtf8String_source_contract {S : Singletons} {E : Env}
    {s t : Invocation} {m : Mem} {p : Ptr} {len : Nat}
    {res : Except Fail ObjId}
    (hs : Invocation.MultiSafe S s)
    (hden : NewUtf8StringSourceDenotes E s t m p len res) :
    Invocation.MultiSafe S t ∧
      ((∃ o st,
          res = .ok o ∧
          PyStr.fromUtf8List ((List.range len).map
              (fun k => memByte m p (p.offset + k * p.width))) = some st ∧
          st.wellFormed ∧ st.scalarOnly ∧ st.codePoints.length ≤ len ∧
          t = s.alloc o (.str st) ∧ t.owned = o :: s.owned) ∨
       (res = .error .pyError ∧
          t = s.raise ⟨.value, "decode", none, none⟩)) := by
  obtain ⟨_, hpw, _, hread, pRaw, n, r, _, _, hn, _, hbyte, hmap⟩ := hden
  have hbyteC := newUtf8String_byte_contract (S := S) (E := E)
    (oracle := memByteOracle m p) (s := s) (t := t) (p := pRaw) (n := n)
    (r := r) hs hbyte
  rcases hbyteC with ⟨hms, hbr⟩
  subst n
  have hsliceToMap : ∀ (q : Int) (k : Nat),
      (memByteOracle m p).slice q k =
        (List.range k).map (fun j => memByte m p (p.offset + j * p.width)) := by
    intro q k
    exact memByteOracle_slice_eq
  refine ⟨hms, ?_⟩
  rcases hbr with
    ⟨o, st, hr, hfrom, hwfS, hscalar, hlen, ht⟩ |
    ⟨hr, e, he, ht⟩
  · have hfromLen : PyStr.fromUtf8List
        ((memByteOracle m p).slice pRaw len) = some st := by
      simpa [Int.toNat_natCast] using hfrom
    have hfromMap : PyStr.fromUtf8List
        ((List.range len).map (fun k => memByte m p (p.offset + k * p.width))) =
        some st := by
      rw [← hsliceToMap pRaw len]
      exact hfromLen
    have hres : res = .ok o := by
      rcases hmap with ⟨o', hr', hres'⟩ | ⟨hrnull, _⟩
      · have hoo : o' = o := by
          rw [hr] at hr'
          injection hr' with h
          exact h.symm
        rw [hoo] at hres'
        exact hres'
      · rw [hr] at hrnull
        cases hrnull
    have hown : t.owned = o :: s.owned := by
      rw [ht]; rfl
    refine Or.inl ⟨o, st, hres, hfromMap, hwfS, hscalar, hlen, ht, hown⟩
  · have hres : res = .error .pyError := by
      rcases hmap with ⟨o', hr', _⟩ | ⟨_, hres'⟩
      · rw [hr] at hr'
        cases hr'
      · exact hres'
    have ht' : t = s.raise ⟨.value, "decode", none, none⟩ := by
      rw [he] at ht
      exact ht
    exact Or.inr ⟨hres, ht'⟩

/-! ## Concrete M1 cells and readability -/

private def singleCellMem (id : AllocId) (c : Cell) : Mem :=
  { cells := fun j => if j = id then some c else none
    gens := fun _ => 0, nextId := id + 1, freeList := [] }

private theorem singleCellMem_WF (id : AllocId) (c : Cell) (hgen : c.gen = 0) :
    (singleCellMem id c).WF := by
  refine ⟨by simp [singleCellMem], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; simp [singleCellMem] at hj
  · intro j c' hc
    unfold singleCellMem at hc ⊢
    by_cases hji : j = id
    · rw [hji] at hc ⊢
      simp only [if_true] at hc ⊢
      rw [Option.some.injEq] at hc
      subst hc
      rw [hgen]
    · simp [hji] at hc
  · intro j hj; simp [singleCellMem] at hj
  · intro j hc
    change j < id + 1
    by_cases hji : j = id
    · rw [hji]; exact Nat.lt_succ_self id
    · unfold singleCellMem at hc; simp [hji] at hc
  · intro j hj
    have hid : (singleCellMem id c).nextId = id + 1 := rfl
    rw [hid] at hj
    unfold singleCellMem
    by_cases hji : j = id
    · subst j; omega
    · simp [hji]

private theorem readable_of_prefix {m : Mem} {p : Ptr} {c : Cell}
    {extent len : Nat}
    (hcell : m.cells p.prov.id = some c) (hgen : c.gen = p.prov.gen)
    (hpOff : p.offset = 0) (hpW : p.width = 1)
    (hcellExt : c.extent = extent)
    (hinit : ∀ i, i < extent → c.init i = true)
    (hlen : len ≤ extent) :
    ∀ k, k < len → p.Readable m k := by
  intro k hk
  refine ⟨c, hcell, hgen, ?_, ?_⟩
  · rw [hpOff, hpW, hcellExt]; omega
  · intro j hj
    rw [hpW] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    have hidx : p.offset + k * p.width + 0 = k := by rw [hpOff, hpW]; omega
    rw [hidx]
    exact hinit k (by omega)

private theorem scratchEmpty_WF_local (m : Mem) : ScratchState.empty.WF m := by
  unfold ScratchState.WF ScratchState.empty
  rfl

private def byteNoAlloc : AllocOp := { alloc := fun _ _ => none }

private theorem byteNoAlloc_admissible : byteNoAlloc.Admissible := by
  intro m n p m' hwf h
  simp [byteNoAlloc] at h

private def byteInline : Nat → UInt8 := fun _ => 0xAA

private def byteInline0 : Nat → UInt8 :=
  cStringInlineWrite byteInline ([0] : List UInt8)

private def byteContent0 : List UInt8 := [0x30] ++ [0]

private def byteInline0Digit : Nat → UInt8 :=
  cStringInlineWrite byteInline byteContent0

private def byteContent123 : List UInt8 := [0x31, 0x32, 0x33] ++ [0]

private def byteInline123 : Nat → UInt8 :=
  cStringInlineWrite byteInline byteContent123

private def byteDocPtr : Ptr := ⟨⟨7, 0⟩, 0, 1, true, false⟩

private def byteDocCell : Cell :=
  { gen := 0, extent := 8,
    bytes := fun i =>
      if i = 0 then 0x31 else if i = 1 then 0x32 else if i = 2 then 0x33 else 0,
    init := fun i => decide (i < 8), refs := 0, borrows := 0, owner := .cpython }

private def byteDocMem : Mem := singleCellMem 7 byteDocCell

private theorem byteDocMem_WF : byteDocMem.WF :=
  singleCellMem_WF 7 byteDocCell rfl

private theorem byteDocMem_readable (len : Nat) (hlen : len ≤ 3) :
    ∀ k, k < len → byteDocPtr.Readable byteDocMem k :=
  readable_of_prefix (c := byteDocCell) (extent := 8)
    (by simp [byteDocMem, singleCellMem, byteDocPtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) (by omega)

private theorem byteDocMem_docSlice :
    cStringDocSlice byteDocMem byteDocPtr 0 3 = [0x31, 0x32, 0x33] := by
  decide

private def byteLongDocCell : Cell :=
  { gen := 0, extent := 304, bytes := fun _ => 0,
    init := fun i => decide (i < 304), refs := 0, borrows := 0, owner := .cpython }

private def byteLongDocMem : Mem := singleCellMem 7 byteLongDocCell

private theorem byteLongDocMem_WF : byteLongDocMem.WF :=
  singleCellMem_WF 7 byteLongDocCell rfl

private theorem byteLongDocMem_readable (len : Nat) (hlen : len ≤ 304) :
    ∀ k, k < len → byteDocPtr.Readable byteLongDocMem k :=
  readable_of_prefix (c := byteLongDocCell) (extent := 304)
    (by simp [byteLongDocMem, singleCellMem, byteDocPtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) hlen

private def byteZeroDocCell : Cell :=
  { gen := 0, extent := 8,
    bytes := fun i => if i = 0 then 0x30 else 0,
    init := fun i => decide (i < 8), refs := 0, borrows := 0, owner := .cpython }

private def byteZeroDocMem : Mem := singleCellMem 7 byteZeroDocCell

private theorem byteZeroDocMem_WF : byteZeroDocMem.WF :=
  singleCellMem_WF 7 byteZeroDocCell rfl

private theorem byteZeroDocMem_readable (len : Nat) (hlen : len ≤ 1) :
    ∀ k, k < len → byteDocPtr.Readable byteZeroDocMem k :=
  readable_of_prefix (c := byteZeroDocCell) (extent := 8)
    (by simp [byteZeroDocMem, singleCellMem, byteDocPtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) (by omega)

private theorem byteZeroDocMem_docSlice :
    cStringDocSlice byteZeroDocMem byteDocPtr 0 1 = [0x30] := by
  decide

private theorem cStringContent_getD_len_local (m : Mem) (doc : Ptr)
    (start len : Nat) :
    (cStringDocSlice m doc start len ++ [0]).getD len 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  have hnot : ¬ len < (cStringDocSlice m doc start len).length := by
    simp [cStringDocSlice]
  rw [if_neg hnot]
  have hsub : len - (cStringDocSlice m doc start len).length = 0 := by
    simp [cStringDocSlice]
  rw [hsub]
  simp

private theorem cStringContentAt_inline_self_local (m : Mem)
    (inline : Nat → UInt8) (doc : Ptr) (start len : Nat) :
    CStringContentAt m
      (cStringInlineWrite inline (cStringDocSlice m doc start len ++ [0]))
      none doc start len := by
  unfold CStringContentAt
  constructor
  · intro i hi
    simp only [cStringBufferByte, cStringInlineWrite]
    rw [if_pos hi]
  · simp only [cStringBufferByte, cStringInlineWrite]
    have hlenlt : len < (cStringDocSlice m doc start len ++ [0]).length := by
      simp [cStringDocSlice]
    rw [if_pos hlenlt]
    exact cStringContent_getD_len_local m doc start len

private theorem cStringContentAt_len_zero_local (m : Mem)
    (inline : Nat → UInt8) (doc : Ptr) :
    CStringContentAt m (cStringInlineWrite inline ([0] : List UInt8))
      none doc 0 0 := by
  simpa [cStringDocSlice] using
    cStringContentAt_inline_self_local m inline doc 0 0

private theorem cStringSource_inline_eq (A : AllocOp) (m : Mem)
    (inline : Nat → UInt8) (doc : Ptr) (start len : Nat)
    (hfit : len + 1 ≤ ScratchState.residentCap ScratchState.empty) :
    cStringSource A m ScratchState.empty inline doc start len =
      .ok none ScratchState.empty m
        (cStringInlineWrite inline (cStringDocSlice m doc start len ++ [0]))
        (cStringDocSlice m doc start len ++ [0]) := by
  unfold cStringSource
  have hscr : scratchEnsure A m ScratchState.empty (len + 1) =
      .ok none ScratchState.empty m := by
    unfold scratchEnsure
    rw [if_pos hfit]
    rfl
  rw [hscr]

private theorem cStringSource_len_zero_local (A : AllocOp) (m : Mem)
    (inline : Nat → UInt8) (doc : Ptr) :
    cStringSource A m ScratchState.empty inline doc 0 0 =
      .ok none ScratchState.empty m (cStringInlineWrite inline ([0] : List UInt8))
        [0] := by
  have h := cStringSource_inline_eq A m inline doc 0 0 (by decide)
  simpa [cStringDocSlice] using h

private theorem cStringDocSlice_length_local (m : Mem) (doc : Ptr)
    (start len : Nat) :
    (cStringDocSlice m doc start len).length = len := by
  simp [cStringDocSlice]

private theorem cStringDocSlice_getD_local {m : Mem} {doc : Ptr}
    {start len j : Nat} (hj : j < len) :
    (cStringDocSlice m doc start len).getD j 0 =
      memByte m doc (doc.offset + (start + j) * doc.width) := by
  rw [List.getD_eq_getElem?_getD]
  have hslice : (cStringDocSlice m doc start len)[j]? =
      some (memByte m doc (doc.offset + (start + j) * doc.width)) := by
    simp only [cStringDocSlice, List.getElem?_map]
    rw [List.getElem?_range (by omega)]
    rfl
  rw [hslice]
  simp

private theorem cStringContent_getD_lt_local {m : Mem} {doc : Ptr}
    {start len i : Nat} (hi : i < len) :
    (cStringDocSlice m doc start len ++ [0]).getD i 0 =
      memByte m doc (doc.offset + (start + i) * doc.width) := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : i < (cStringDocSlice m doc start len).length := by
    rw [cStringDocSlice_length_local]
    exact hi
  rw [List.getElem?_append_left hlen]
  rw [← List.getD_eq_getElem?_getD]
  exact cStringDocSlice_getD_local hi

private theorem cStringDocSlice_replicate {m : Mem} {doc : Ptr}
    {start len : Nat} {b : UInt8}
    (h : ∀ k, k < len →
      memByte m doc (doc.offset + (start + k) * doc.width) = b) :
    cStringDocSlice m doc start len = List.replicate len b := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < len
  · have hL : k < (cStringDocSlice m doc start len).length := by
      rw [cStringDocSlice_length_local]
      exact hk
    have hR : k < (List.replicate len b).length := by
      simp [hk]
    rw [List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hR]
    simp only [cStringDocSlice, List.getElem_map, List.getElem_range]
    rw [h k hk]
    simp
  · have hL : ¬ k < (cStringDocSlice m doc start len).length := by
      rw [cStringDocSlice_length_local]
      exact hk
    have hR : ¬ k < (List.replicate len b).length := by
      simp [hk]
    rw [List.getElem?_eq_none_iff.mpr (by omega),
      List.getElem?_eq_none_iff.mpr (by omega)]

private theorem byteMemByte_store_of_outside {m m' : Mem} {p : Ptr}
    {i v idx : Nat}
    (h : p.store? m i v = .ok m')
    (hout : ¬ (p.offset + i * p.width ≤ idx ∧
      idx < p.offset + i * p.width + p.width)) :
    memByte m' p idx = memByte m p idx := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := Ptr.store?_ok_shape h
  rw [hm']
  unfold memByte
  rw [show (m.setCell p.prov.id
      (c.writeBytes (p.offset + i * p.width) v p.width)).cells p.prov.id =
      some (c.writeBytes (p.offset + i * p.width) v p.width) by
        simp [Mem.setCell]]
  rw [hl]
  simp only
  have hnot : ¬ (idx < p.offset + i * p.width + p.width ∧
      p.offset + i * p.width ≤ idx) := by
    intro hh; exact hout ⟨hh.2, hh.1⟩
  simp [Cell.writeBytes, hnot]

private theorem byteMemByte_store_at_width_one {m m' : Mem} {p : Ptr}
    {i v : Nat} (h : p.store? m i v = .ok m') (hw : p.width = 1) :
    memByte m' p (p.offset + i * p.width) = UInt8.ofNat v := by
  obtain ⟨c, hl, _, _, _, hm'⟩ := Ptr.store?_ok_shape h
  rw [hm']
  unfold memByte
  rw [show (m.setCell p.prov.id
      (c.writeBytes (p.offset + i * p.width) v p.width)).cells p.prov.id =
      some (c.writeBytes (p.offset + i * p.width) v p.width) by
        simp [Mem.setCell]]
  simp only
  exact Cell.writeBytes_bytes_self (by omega) c (p.offset + i * p.width) v

private theorem byteCStringHeapFinish_spec {p doc : Ptr} {start len : Nat}
    {m : Mem}
    (hwf : m.WF) (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hpOff : p.offset = 0) (hpW : p.width = 1) (hpC : p.isConst = false)
    (hpCell : ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      len + 1 ≤ c.extent)
    (hid : p.prov.id ≠ doc.prov.id) :
    ∃ m' : Mem,
      cStringHeapFinish p doc start len m = .ok m' ∧ m'.WF ∧
      (∀ id : AllocId, id ≠ p.prov.id → m'.cells id = m.cells id) ∧
      (∀ j, j < len →
        memByte m' p (p.offset + (0 + j) * p.width) =
          memByte m doc (doc.offset + (start + j) * doc.width)) ∧
      memByte m' p (p.offset + len * p.width) = 0 ∧
      (∃ c c', m.cells p.prov.id = some c ∧ m'.cells p.prov.id = some c' ∧
        c'.gen = c.gen ∧ c'.extent = c.extent ∧ c'.owner = c.owner ∧
        c'.refs = c.refs ∧ c'.borrows = c.borrows) := by
  obtain ⟨c, hc, hgen, hext⟩ := hpCell
  have hdst : ∀ j, j < len → p.InBounds m (0 + j) := by
    intro j hj
    refine ⟨c, hc, hgen, ?_⟩
    rw [hpOff, hpW]
    omega
  obtain ⟨m1, hcopy, hwf1, hother1, hcontent, hmeta⟩ :=
    copyRange_content (dst := p) (src := doc) (db := 0) (sb := start) (n := len)
      hid hpW hpC hdocW hwf hread hdst
  obtain ⟨c1, hc1, hgen1, hext1, hown1, hrefs1, hbors1⟩ := hmeta c hc
  have hbnd1 : p.InBounds m1 len := by
    refine ⟨c1, hc1, ?_, ?_⟩
    · rw [hgen1]; exact hgen
    · rw [hpOff, hpW, hext1]; omega
  have hW : p.Writable m1 len := ⟨hpC, hbnd1⟩
  obtain ⟨m2, hstore⟩ := Ptr.writable_store (v := 0) hW
  have hfin : cStringHeapFinish p doc start len m = .ok m2 := by
    simp [cStringHeapFinish, hcopy, hstore]
  have hframe : ∀ id : AllocId, id ≠ p.prov.id → m2.cells id = m.cells id := by
    intro id hid'
    rw [Ptr.store_cells_other hstore hid']
    exact hother1 id hid'
  have hbytes : ∀ j, j < len →
      memByte m2 p (p.offset + (0 + j) * p.width) =
        memByte m doc (doc.offset + (start + j) * doc.width) := by
    intro j hj
    have hout : ¬ (p.offset + len * p.width ≤ p.offset + (0 + j) * p.width ∧
        p.offset + (0 + j) * p.width < p.offset + len * p.width + p.width) := by
      intro hcon
      rw [hpOff, hpW] at hcon
      omega
    calc memByte m2 p (p.offset + (0 + j) * p.width)
        = memByte m1 p (p.offset + (0 + j) * p.width) :=
            byteMemByte_store_of_outside hstore hout
      _ = memByte m doc (doc.offset + (start + j) * doc.width) := hcontent j hj
  have hnul : memByte m2 p (p.offset + len * p.width) = 0 := by
    have hinside := byteMemByte_store_at_width_one hstore hpW (i := len) (v := 0)
    simpa using hinside
  obtain ⟨c2, hc2, hgen2, hext2, hown2, hrefs2, hbors2⟩ :=
    Ptr.store?_meta hstore hc1
  refine ⟨m2, hfin, Ptr.store_wf hwf1 hstore, hframe, hbytes, hnul, ?_⟩
  exact ⟨c, c2, hc, hc2, hgen2.trans hgen1, hext2.trans hext1,
    hown2.trans hown1, hrefs2.trans hrefs1, hbors2.trans hbors1⟩

private theorem cStringSource_heap_reuse {A : AllocOp} {m : Mem}
    {scr : ScratchState} {p doc : Ptr} {start len : Nat}
    {inline : Nat → UInt8}
    (hwf : m.WF) (hswf : scr.WF m) (hptr : scr.ptr = some p)
    (hfit : len + 1 ≤ scr.cap)
    (hdocW : doc.width = 1)
    (hread : ∀ k, k < len → doc.Readable m (start + k))
    (hid : p.prov.id ≠ doc.prov.id) :
    ∃ m' : Mem,
      cStringSource A m scr inline doc start len =
        .ok (some p) scr m' inline (cStringDocSlice m doc start len ++ [0]) ∧
      m'.WF ∧
      CStringContentAt m' inline (some p) doc start len ∧
      (cStringByteOracle m' inline (some p)).slice (cStringPtrScalar (some p))
          (len + 1) = cStringDocSlice m doc start len ++ [0] := by
  obtain ⟨_, _, hpOff, hpW, hpCin, _, c, hc, hgen, _, hcext, _, _⟩ :=
    ScratchState.WF_some hswf hptr
  have hpCell : ∃ c : Cell, m.cells p.prov.id = some c ∧ c.gen = p.prov.gen ∧
      len + 1 ≤ c.extent := by
    refine ⟨c, hc, hgen, ?_⟩
    rw [hcext]
    exact hfit
  obtain ⟨m', hfin, hwf', hframe, hbytes, hnul, _⟩ :=
    byteCStringHeapFinish_spec hwf hdocW hread hpOff hpW hpCin hpCell hid
  have hscrEnsure : scratchEnsure A m scr (len + 1) = .ok (some p) scr m := by
    unfold scratchEnsure
    have hres : len + 1 ≤ scr.residentCap := by
      simp [ScratchState.residentCap, hptr]
      exact hfit
    rw [if_pos hres, hptr]
  have hsrc : cStringSource A m scr inline doc start len =
      .ok (some p) scr m' inline (cStringDocSlice m doc start len ++ [0]) := by
    unfold cStringSource
    rw [hscrEnsure]
    dsimp only
    rw [hfin]
  have hdocCells : m'.cells doc.prov.id = m.cells doc.prov.id :=
    hframe doc.prov.id (by intro hEq; exact hid hEq.symm)
  have hdocMemByte : ∀ idx, memByte m' doc idx = memByte m doc idx := by
    intro idx
    unfold memByte
    rw [hdocCells]
  have hdocSliceEq : cStringDocSlice m' doc start len =
      cStringDocSlice m doc start len := by
    unfold cStringDocSlice
    apply List.map_congr_left
    intro k _
    exact hdocMemByte _
  have hbytes' : ∀ j, j < len →
      memByte m' p (p.offset + j * p.width) =
        memByte m doc (doc.offset + (start + j) * doc.width) := by
    intro j hj
    simpa using hbytes j hj
  have hC : CStringContentAt m' inline (some p) doc start len := by
    unfold CStringContentAt
    constructor
    · intro i hi
      by_cases hlt : i < len
      · have hget := cStringContent_getD_lt_local (m := m') (doc := doc)
          (start := start) (len := len) (i := i) hlt
        have hbuf : cStringBufferByte m' inline (some p) i =
            memByte m' p (p.offset + i * p.width) := by
          simp [cStringBufferByte]
        rw [hbuf, hget, hbytes' i hlt]
        exact (hdocMemByte _).symm
      · have hieq : i = len := by
          have hlenContent : (cStringDocSlice m' doc start len ++ [0]).length =
              len + 1 := by simp [cStringDocSlice]
          omega
        rw [hieq]
        have hget := cStringContent_getD_len_local m' doc start len
        have hbuf : cStringBufferByte m' inline (some p) len =
            memByte m' p (p.offset + len * p.width) := by
          simp [cStringBufferByte]
        rw [hbuf, hget]
        exact hnul
    · have hbuf : cStringBufferByte m' inline (some p) len =
          memByte m' p (p.offset + len * p.width) := by
        simp [cStringBufferByte]
      rw [hbuf]
      exact hnul
  have horacle := cStringByteOracle_slice_eq hC
  refine ⟨m', hsrc, hwf', hC, ?_⟩
  rw [horacle, hdocSliceEq]

private theorem sampleInvocation_multiSafe_byte :
    Invocation.MultiSafe sampleSingletons sampleInvocation :=
  (by decide : Invocation.Safe sampleSingletons sampleInvocation).toMultiSafe

private def byteSampleNoErr : Invocation := { sampleInvocation with err := none }

private theorem byteSampleNoErr_multiSafe :
    Invocation.MultiSafe sampleSingletons byteSampleNoErr :=
  (by decide : Invocation.Safe sampleSingletons byteSampleNoErr).toMultiSafe

private theorem longFromString_pre_none_local (E : Env)
    (s : Invocation) :
    (longFromString E).pre s [.num (cStringPtrScalar none), .num 0, .num 10] := by
  unfold longFromString
  dsimp only
  decide

private theorem stringToDouble_pre_none_local (E : Env)
    (s : Invocation) :
    (stringToDouble E).pre s [.num (cStringPtrScalar none), .num 0, .obj none] := by
  unfold stringToDouble
  dsimp only
  decide

private theorem floatFromDouble_postErr_local (E : Env) (s : Invocation)
    (f : Float) :
    (floatFromDouble E).postErr s [.num (floatBitsInt f)] .null []
      ⟨.memory, "float", none, none⟩
      (s.raise ⟨.memory, "float", none, none⟩) := by
  unfold floatFromDouble
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Concrete heap-scratch memories for pointer-slot witnesses -/

private def byteScratchPtr : Ptr := ⟨⟨8, 0⟩, 0, 1, false, false⟩

private def byteScratchCell : Cell :=
  { gen := 0, extent := 512, bytes := fun _ => 0, init := fun _ => true,
    refs := 0, borrows := 0, owner := .zig }

private def byteLimitScratchCell : Cell :=
  { gen := 0, extent := 8192, bytes := fun _ => 0, init := fun _ => true,
    refs := 0, borrows := 0, owner := .zig }

private def twoCellMem (c7 c8 : Cell) : Mem :=
  { cells := fun j =>
      if j = 7 then some c7 else if j = 8 then some c8 else none
    gens := fun _ => 0, nextId := 9, freeList := [] }

private theorem twoCellMem_WF (c7 c8 : Cell)
    (h7 : c7.gen = 0) (h8 : c8.gen = 0) :
    (twoCellMem c7 c8).WF := by
  refine ⟨by simp [twoCellMem], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; simp [twoCellMem] at hj
  · intro j c hc
    unfold twoCellMem at hc ⊢
    by_cases h70 : j = 7
    · subst j
      have hc' : some c7 = some c := by simpa [twoCellMem] using hc
      have hce : c7 = c := Option.some.inj hc'
      subst hce
      rw [h7]
    · by_cases h80 : j = 8
      · subst j
        have hc' : some c8 = some c := by
          simpa [twoCellMem, show (8 : Nat) ≠ 7 by decide] using hc
        have hce : c8 = c := Option.some.inj hc'
        subst hce
        rw [h8]
      · simp [h70, h80] at hc
  · intro j hj; simp [twoCellMem] at hj
  · intro j hc
    change j < 9
    by_cases h70 : j = 7
    · subst j; decide
    · by_cases h80 : j = 8
      · subst j; decide
      · unfold twoCellMem at hc; simp [h70, h80] at hc
  · intro j hj
    change 9 ≤ j at hj
    have h70 : j ≠ 7 := by omega
    have h80 : j ≠ 8 := by omega
    unfold twoCellMem; simp [h70, h80]

private def byteHeapMem : Mem := twoCellMem byteDocCell byteScratchCell
private def byteHeapScratch : ScratchState := ⟨some byteScratchPtr, 512⟩

private theorem byteHeapMem_WF : byteHeapMem.WF :=
  twoCellMem_WF byteDocCell byteScratchCell rfl rfl

private theorem byteHeapScratch_WF : byteHeapScratch.WF byteHeapMem := by
  unfold byteHeapScratch ScratchState.WF
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨byteScratchCell, by simp [byteHeapMem, twoCellMem, byteScratchPtr],
    rfl, rfl, rfl, rfl, rfl⟩

private theorem byteHeapMem_readable (len : Nat) (hlen : len ≤ 3) :
    ∀ k, k < len → byteDocPtr.Readable byteHeapMem k :=
  readable_of_prefix (c := byteDocCell) (extent := 8)
    (by simp [byteHeapMem, twoCellMem, byteDocPtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) (by omega)

private theorem byteHeapMem_docSlice :
    cStringDocSlice byteHeapMem byteDocPtr 0 3 = [0x31, 0x32, 0x33] := by
  decide

private def byteLimitDocCell : Cell :=
  { gen := 0, extent := 4304,
    bytes := fun i => if i < maxDecimalDigits + 1 then 0x31 else 0,
    init := fun i => decide (i < 4304), refs := 0, borrows := 0, owner := .cpython }

private def byteLimitMem : Mem := twoCellMem byteLimitDocCell byteLimitScratchCell
private def byteLimitScratch : ScratchState := ⟨some byteScratchPtr, 8192⟩

private theorem byteLimitMem_WF : byteLimitMem.WF :=
  twoCellMem_WF byteLimitDocCell byteLimitScratchCell rfl rfl

private theorem byteLimitScratch_WF : byteLimitScratch.WF byteLimitMem := by
  unfold byteLimitScratch ScratchState.WF
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨byteLimitScratchCell,
    by simp [byteLimitMem, twoCellMem, byteScratchPtr],
    rfl, rfl, rfl, rfl, rfl⟩

private theorem byteLimitMem_readable :
    ∀ k, k < maxDecimalDigits + 1 → byteDocPtr.Readable byteLimitMem k :=
  readable_of_prefix (c := byteLimitDocCell) (extent := 4304)
    (by simp [byteLimitMem, twoCellMem, byteDocPtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) (by decide)

private theorem byteLimitMem_docSlice :
    cStringDocSlice byteLimitMem byteDocPtr 0 (maxDecimalDigits + 1) =
      List.replicate (maxDecimalDigits + 1) 0x31 := by
  apply cStringDocSlice_replicate
  intro k hk
  have hidx : byteDocPtr.offset + (0 + k) * byteDocPtr.width = k := by
    simp [byteDocPtr]
  rw [hidx]
  simp [memByte, byteLimitMem, twoCellMem, byteDocPtr, byteLimitDocCell, hk]

private def byteDigitLimitContent : List UInt8 :=
  List.replicate (maxDecimalDigits + 1) 0x31 ++ [0]

/-! ### `newBigInt` witnesses -/

private theorem byteDocMem_docContentAt :
    CStringContentAt byteDocMem byteInline123 none byteDocPtr 0 3 := by
  have h := cStringContentAt_inline_self_local byteDocMem byteInline byteDocPtr 0 3
  simpa [byteInline123, byteContent123, byteDocMem_docSlice] using h

theorem witness_newBigInt_source_success_heap :
    ∃ m' : Mem,
      cStringSource m1Alloc byteHeapMem byteHeapScratch byteInline
          byteDocPtr 0 3 =
        .ok (some byteScratchPtr) byteHeapScratch m' byteInline byteContent123 ∧
      CStringContentAt m' byteInline (some byteScratchPtr) byteDocPtr 0 3 ∧
      NewBigIntByteDenotes pinnedEnv m1Alloc sampleInvocation
          (sampleInvocation.alloc 9 (.int (PyLong.ofInt 123)))
          byteHeapMem m' byteHeapScratch byteHeapScratch
          byteInline byteInline byteDocPtr 0 3 (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
          (sampleInvocation.alloc 9 (.int (PyLong.ofInt 123))) := by
  let s : Invocation := sampleInvocation
  let t : Invocation := s.alloc 9 (.int (PyLong.ofInt 123))
  obtain ⟨m', hsrcRaw, _, hC, _⟩ :=
    cStringSource_heap_reuse (A := m1Alloc) (m := byteHeapMem)
      (scr := byteHeapScratch) (p := byteScratchPtr) (doc := byteDocPtr)
      (start := 0) (len := 3) (inline := byteInline)
      byteHeapMem_WF byteHeapScratch_WF rfl (by decide) rfl
      (by intro k hk; simpa using byteHeapMem_readable 3 (by decide) k hk)
      (by decide)
  have hsrc : cStringSource m1Alloc byteHeapMem byteHeapScratch byteInline
      byteDocPtr 0 3 =
      .ok (some byteScratchPtr) byteHeapScratch m' byteInline byteContent123 := by
    have h := hsrcRaw
    rw [byteHeapMem_docSlice] at h
    simpa [byteContent123] using h
  have hcall : LongFromStringByteCall pinnedEnv s (some byteScratchPtr)
      byteContent123 (.ok 9) t := by
    unfold LongFromStringByteCall
    have hparse : parseDecimalLong byteContent123 = .ok 123 := by decide
    dsimp only
    refine ⟨?_, ?_⟩
    · unfold longFromString
      dsimp only
      exact ⟨cStringPtrScalar_pos (some byteScratchPtr), rfl⟩
    · rw [hparse]
      dsimp only
      refine ⟨[], 9, PyLong.ofInt 123, ?_, rfl,
        PyLong.ofInt_wellFormed 123, rfl, rfl⟩
      unfold longFromString
      dsimp only
      exact ⟨9, PyLong.ofInt 123, rfl, PyLong.ofInt_wellFormed 123,
        by decide, by decide, by decide, rfl⟩
  have hden : NewBigIntByteDenotes pinnedEnv m1Alloc s t
      byteHeapMem m' byteHeapScratch byteHeapScratch
      byteInline byteInline byteDocPtr 0 3 (.ok 9) := by
    right
    refine ⟨some byteScratchPtr, byteHeapScratch, m', byteInline, byteContent123,
      hsrc, ?_, hC, hcall, rfl, rfl, rfl⟩
    rw [byteHeapMem_docSlice]
    rfl
  have hc := newBigInt_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible byteHeapMem_WF
    byteHeapScratch_WF rfl
    (by intro k hk; simpa using byteHeapMem_readable 3 (by decide) k hk)
    (by
      intro p hp
      have hp' : byteScratchPtr = p := by
        simpa [byteHeapScratch] using hp
      subst hp'
      decide)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨m', hsrc, hC, hden, hms⟩

theorem witness_newBigInt_source_digitLimit :
    ∃ m' : Mem,
      cStringSource m1Alloc byteLimitMem byteLimitScratch byteInline
          byteDocPtr 0 (maxDecimalDigits + 1) =
        .ok (some byteScratchPtr) byteLimitScratch m' byteInline
          byteDigitLimitContent ∧
      parseDecimalLong (cStringDocSlice byteLimitMem byteDocPtr 0
          (maxDecimalDigits + 1) ++ [0]) = .digitLimit ∧
      LongFromStringByteCall pinnedEnv sampleInvocation (some byteScratchPtr)
          byteDigitLimitContent (.error .pyError)
          (sampleInvocation.raise ⟨.value, "digit limit", none, none⟩) ∧
      NewBigIntByteDenotes pinnedEnv m1Alloc sampleInvocation
          (sampleInvocation.raise ⟨.value, "digit limit", none, none⟩)
          byteLimitMem m' byteLimitScratch byteLimitScratch
          byteInline byteInline byteDocPtr 0 (maxDecimalDigits + 1)
          (.error .pyError) ∧
      Invocation.MultiSafe sampleSingletons
          (sampleInvocation.raise ⟨.value, "digit limit", none, none⟩) := by
  let s : Invocation := sampleInvocation
  let eLim : PyErr := ⟨.value, "digit limit", none, none⟩
  let t : Invocation := s.raise eLim
  obtain ⟨m', hsrcRaw, _, hC, _⟩ :=
    cStringSource_heap_reuse (A := m1Alloc) (m := byteLimitMem)
      (scr := byteLimitScratch) (p := byteScratchPtr) (doc := byteDocPtr)
      (start := 0) (len := maxDecimalDigits + 1) (inline := byteInline)
      byteLimitMem_WF byteLimitScratch_WF rfl (by decide) rfl
      (by intro k hk; simpa using byteLimitMem_readable k hk)
      (by decide)
  have hsrc : cStringSource m1Alloc byteLimitMem byteLimitScratch byteInline
      byteDocPtr 0 (maxDecimalDigits + 1) =
      .ok (some byteScratchPtr) byteLimitScratch m' byteInline
        byteDigitLimitContent := by
    have h := hsrcRaw
    rw [byteLimitMem_docSlice] at h
    simpa [byteDigitLimitContent] using h
  have hparseContent : parseDecimalLong byteDigitLimitContent = .digitLimit := by
    simpa [byteDigitLimitContent] using witness_parseDecimalLong_digitLimit
  have hparseDoc : parseDecimalLong (cStringDocSlice byteLimitMem byteDocPtr 0
      (maxDecimalDigits + 1) ++ [0]) = .digitLimit := by
    rw [byteLimitMem_docSlice]
    exact hparseContent
  have hcall : LongFromStringByteCall pinnedEnv s (some byteScratchPtr)
      byteDigitLimitContent (.error .pyError) t := by
    unfold LongFromStringByteCall
    dsimp only
    refine ⟨?_, ?_⟩
    · unfold longFromString
      dsimp only
      exact ⟨cStringPtrScalar_pos (some byteScratchPtr), rfl⟩
    · rw [hparseContent]
      dsimp only
      refine ⟨[], eLim, ?_, rfl, rfl, rfl⟩
      unfold longFromString
      dsimp only
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hden : NewBigIntByteDenotes pinnedEnv m1Alloc s t
      byteLimitMem m' byteLimitScratch byteLimitScratch
      byteInline byteInline byteDocPtr 0 (maxDecimalDigits + 1)
      (.error .pyError) := by
    right
    refine ⟨some byteScratchPtr, byteLimitScratch, m', byteInline,
      byteDigitLimitContent, hsrc, ?_, hC, hcall, rfl, rfl, rfl⟩
    rw [byteLimitMem_docSlice]
    rfl
  have hc := newBigInt_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible byteLimitMem_WF
    byteLimitScratch_WF rfl
    (by intro k hk; simpa using byteLimitMem_readable k hk)
    (by
      intro p hp
      have hp' : byteScratchPtr = p := by
        simpa [byteLimitScratch] using hp
      subst hp'
      decide)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  refine ⟨m', hsrc, hparseDoc, hcall, hden, hms⟩

theorem witness_newBigInt_source_success :
    NewBigIntByteDenotes pinnedEnv m1Alloc sampleInvocation
        (sampleInvocation.alloc 9 (.int (PyLong.ofInt 123)))
        byteDocMem byteDocMem ScratchState.empty ScratchState.empty
        byteInline byteInline123 byteDocPtr 0 3 (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.int (PyLong.ofInt 123))) ∧
      (sampleInvocation.alloc 9 (.int (PyLong.ofInt 123))).owned =
        9 :: sampleInvocation.owned := by
  let s : Invocation := sampleInvocation
  let t : Invocation := s.alloc 9 (.int (PyLong.ofInt 123))
  have hsrc : cStringSource m1Alloc byteDocMem ScratchState.empty byteInline
      byteDocPtr 0 3 =
      .ok none ScratchState.empty byteDocMem byteInline123 byteContent123 := by
    have h := cStringSource_inline_eq m1Alloc byteDocMem byteInline byteDocPtr 0 3
      (by decide)
    simpa [byteInline123, byteContent123, byteDocMem_docSlice] using h
  have hcall : LongFromStringByteCall pinnedEnv s none byteContent123 (.ok 9) t := by
    unfold LongFromStringByteCall
    have hparse : parseDecimalLong byteContent123 = .ok 123 := by decide
    dsimp only
    refine ⟨longFromString_pre_none_local pinnedEnv s, ?_⟩
    simp only [hparse]
    refine ⟨[], 9, PyLong.ofInt 123, ?_, rfl,
      PyLong.ofInt_wellFormed 123, rfl, rfl⟩
    unfold longFromString
    dsimp only
    exact ⟨9, PyLong.ofInt 123, rfl, PyLong.ofInt_wellFormed 123,
      by decide, by decide, by decide, rfl⟩
  have hCA : CStringContentAt byteDocMem byteInline123 none byteDocPtr 0 3 :=
    byteDocMem_docContentAt
  have hden : NewBigIntByteDenotes pinnedEnv m1Alloc s t
      byteDocMem byteDocMem ScratchState.empty ScratchState.empty
      byteInline byteInline123 byteDocPtr 0 3 (.ok 9) := by
    right
    refine ⟨none, ScratchState.empty, byteDocMem, byteInline123, byteContent123,
      hsrc, ?_, hCA, hcall, rfl, rfl, rfl⟩
    rw [byteDocMem_docSlice]
    rfl
  have hc := newBigInt_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible byteDocMem_WF
    (scratchEmpty_WF_local byteDocMem) rfl
    (by intro k hk; simpa using byteDocMem_readable 3 (by decide) k hk)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  refine ⟨hden, hms, ?_⟩
  change (sampleInvocation.alloc 9 (.int (PyLong.ofInt 123))).owned =
    9 :: sampleInvocation.owned
  rfl

theorem witness_newBigInt_source_invalid :
    NewBigIntByteDenotes pinnedEnv m1Alloc sampleInvocation
        (sampleInvocation.raise ⟨.value, "invalid", none, none⟩)
        Mem.empty Mem.empty ScratchState.empty ScratchState.empty
        byteInline byteInline0 byteDocPtr 0 0 (.error .pyError) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.raise ⟨.value, "invalid", none, none⟩) := by
  let s : Invocation := sampleInvocation
  let t : Invocation := s.raise ⟨.value, "invalid", none, none⟩
  have hsrc : cStringSource m1Alloc Mem.empty ScratchState.empty byteInline
      byteDocPtr 0 0 =
      .ok none ScratchState.empty Mem.empty byteInline0 ([0] : List UInt8) := by
    simpa [byteInline0] using cStringSource_len_zero_local m1Alloc Mem.empty byteInline byteDocPtr
  have hCA : CStringContentAt Mem.empty byteInline0 none byteDocPtr 0 0 := by
    simpa [byteInline0] using cStringContentAt_len_zero_local Mem.empty byteInline byteDocPtr
  have hcall : LongFromStringByteCall pinnedEnv s none [0] (.error .pyError) t := by
    unfold LongFromStringByteCall
    dsimp only
    refine ⟨longFromString_pre_none_local pinnedEnv s, ?_⟩
    have hparse : parseDecimalLong [0] = .invalid := by decide
    rw [hparse]
    dsimp only
    refine ⟨rfl, ⟨.value, "invalid", none, none⟩, rfl, rfl⟩
  have hden : NewBigIntByteDenotes pinnedEnv m1Alloc s t
      Mem.empty Mem.empty ScratchState.empty ScratchState.empty
      byteInline byteInline0 byteDocPtr 0 0 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, byteInline0, [0],
      hsrc, ?_, hCA, hcall, rfl, rfl, rfl⟩
    simp [cStringDocSlice]
  have hc := newBigInt_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible Mem.empty_WF
    (scratchEmpty_WF_local Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨hden, hms⟩

theorem witness_newBigInt_source_cStringFail :
    NewBigIntByteDenotes pinnedEnv byteNoAlloc sampleInvocation
        sampleInvocation byteLongDocMem byteLongDocMem
        ScratchState.empty ScratchState.empty byteInline byteInline
        byteDocPtr 0 256 (.error .noMemory) ∧
      Invocation.MultiSafe sampleSingletons sampleInvocation := by
  let s : Invocation := sampleInvocation
  have hscr : scratchEnsure byteNoAlloc byteLongDocMem ScratchState.empty 257 =
      .fail byteLongDocMem := by
    have hnot : ¬ (257 ≤ ScratchState.residentCap ScratchState.empty) := by decide
    have hg : growCapAux (257 + 1)
        (if ScratchState.empty.cap = 0 then scratchInlineCap else ScratchState.empty.cap) 257 =
        some 512 := by decide
    unfold scratchEnsure
    rw [if_neg hnot]
    dsimp only
    rw [hg]
    simp [byteNoAlloc]
  have hsrc : cStringSource byteNoAlloc byteLongDocMem ScratchState.empty
      byteInline byteDocPtr 0 256 =
      .fail byteLongDocMem ScratchState.empty byteInline := by
    unfold cStringSource
    rw [hscr]
  have hden : NewBigIntByteDenotes pinnedEnv byteNoAlloc s s
      byteLongDocMem byteLongDocMem ScratchState.empty ScratchState.empty
      byteInline byteInline byteDocPtr 0 256 (.error .noMemory) := by
    left
    exact ⟨byteLongDocMem, ScratchState.empty, byteInline, hsrc,
      rfl, rfl, rfl, rfl, rfl⟩
  have hc := newBigInt_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := byteNoAlloc) byteNoAlloc_admissible byteLongDocMem_WF
    (scratchEmpty_WF_local byteLongDocMem) rfl
    (by intro k hk; simpa using byteLongDocMem_readable 256 (by decide) k hk)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨hden, hms⟩

/-! ### `newFloatLexeme` witnesses -/

private theorem byteDocMem_float123 :
    ∃ f : Float, floatOfDecimalBytes byteContent123 = some f := by
  refine ⟨Float.ofModel (Float.Model.ofScientific 123 0), ?_⟩
  simp [floatOfDecimalBytes, cStringBytes, byteContent123,
    parseDecimalFloatList, takeDigits, takeDigitsAux]

private theorem byteZeroDocMem_float0 :
    ∃ f : Float, floatOfDecimalBytes byteContent0 = some f := by
  refine ⟨Float.ofModel (Float.Model.ofScientific 0 0), ?_⟩
  simp [floatOfDecimalBytes, cStringBytes, byteContent0,
    parseDecimalFloatList, takeDigits, takeDigitsAux]

theorem witness_newFloatLexeme_source_success_heap :
    ∃ (f : Float) (m' : Mem),
      cStringSource m1Alloc byteHeapMem byteHeapScratch byteInline
          byteDocPtr 0 3 =
        .ok (some byteScratchPtr) byteHeapScratch m' byteInline byteContent123 ∧
      CStringContentAt m' byteInline (some byteScratchPtr) byteDocPtr 0 3 ∧
      floatOfDecimalBytes byteContent123 = some f ∧
      NewFloatLexemeByteDenotes pinnedEnv m1Alloc byteSampleNoErr
          (byteSampleNoErr.alloc 9 (.float f))
          byteHeapMem m' byteHeapScratch byteHeapScratch
          byteInline byteInline byteDocPtr 0 3 (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
          (byteSampleNoErr.alloc 9 (.float f)) := by
  obtain ⟨f, hf⟩ := byteDocMem_float123
  let s : Invocation := byteSampleNoErr
  let t : Invocation := s.alloc 9 (.float f)
  obtain ⟨m', hsrcRaw, _, hC, _⟩ :=
    cStringSource_heap_reuse (A := m1Alloc) (m := byteHeapMem)
      (scr := byteHeapScratch) (p := byteScratchPtr) (doc := byteDocPtr)
      (start := 0) (len := 3) (inline := byteInline)
      byteHeapMem_WF byteHeapScratch_WF rfl (by decide) rfl
      (by intro k hk; simpa using byteHeapMem_readable 3 (by decide) k hk)
      (by decide)
  have hsrc : cStringSource m1Alloc byteHeapMem byteHeapScratch byteInline
      byteDocPtr 0 3 =
      .ok (some byteScratchPtr) byteHeapScratch m' byteInline byteContent123 := by
    have h := hsrcRaw
    rw [byteHeapMem_docSlice] at h
    simpa [byteContent123] using h
  have hcall : FloatLexemeByteCall pinnedEnv s (some byteScratchPtr)
      byteContent123 (.ok 9) t := by
    unfold FloatLexemeByteCall
    dsimp only
    simp only [hf]
    refine ⟨?_, Or.inr ?_⟩
    · unfold stringToDouble
      dsimp only
      exact cStringPtrScalar_pos (some byteScratchPtr)
    · refine ⟨[], s, ?_, ?_, ?_, Or.inl ?_⟩
      · unfold stringToDouble
        dsimp only
        exact ⟨f, rfl, rfl⟩
      · unfold errOccurred
        dsimp only
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · unfold floatFromDouble
        dsimp only
        exact floatBitsInt_range f
      · refine ⟨[], 9, ?_, rfl⟩
        unfold floatFromDouble
        dsimp only
        refine ⟨?_, rfl⟩
        rw [float_ofBits_floatBitsInt f]
        exact ⟨9, rfl, by decide, by decide, by decide, rfl⟩
  have hden : NewFloatLexemeByteDenotes pinnedEnv m1Alloc s t
      byteHeapMem m' byteHeapScratch byteHeapScratch
      byteInline byteInline byteDocPtr 0 3 (.ok 9) := by
    right
    refine ⟨some byteScratchPtr, byteHeapScratch, m', byteInline, byteContent123,
      hsrc, ?_, hC, hcall, rfl, rfl, rfl⟩
    rw [byteHeapMem_docSlice]
    rfl
  have hc := newFloatLexeme_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible byteHeapMem_WF
    byteHeapScratch_WF rfl
    (by intro k hk; simpa using byteHeapMem_readable 3 (by decide) k hk)
    (by
      intro p hp
      have hp' : byteScratchPtr = p := by
        simpa [byteHeapScratch] using hp
      subst hp'
      decide)
    (by decide) byteSampleNoErr_multiSafe hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨f, m', hsrc, hC, hf, hden, hms⟩

theorem witness_newFloatLexeme_source_success :
    ∃ f : Float,
      NewFloatLexemeByteDenotes pinnedEnv m1Alloc byteSampleNoErr
        (byteSampleNoErr.alloc 9 (.float f))
        byteDocMem byteDocMem ScratchState.empty ScratchState.empty
        byteInline byteInline123 byteDocPtr 0 3 (.ok 9) ∧
      floatOfDecimalBytes byteContent123 = some f ∧
      Invocation.MultiSafe sampleSingletons
        (byteSampleNoErr.alloc 9 (.float f)) ∧
      (byteSampleNoErr.alloc 9 (.float f)).owned =
        9 :: byteSampleNoErr.owned := by
  obtain ⟨f, hf⟩ := byteDocMem_float123
  let s : Invocation := byteSampleNoErr
  let t : Invocation := s.alloc 9 (.float f)
  have hsrc : cStringSource m1Alloc byteDocMem ScratchState.empty byteInline
      byteDocPtr 0 3 =
      .ok none ScratchState.empty byteDocMem byteInline123 byteContent123 := by
    have h := cStringSource_inline_eq m1Alloc byteDocMem byteInline byteDocPtr 0 3
      (by decide)
    simpa [byteInline123, byteContent123, byteDocMem_docSlice] using h
  have hcall : FloatLexemeByteCall pinnedEnv s none byteContent123 (.ok 9) t := by
    unfold FloatLexemeByteCall
    dsimp only
    simp only [hf]
    refine ⟨stringToDouble_pre_none_local pinnedEnv s, Or.inr ?_⟩
    refine ⟨[], s, ?_, ?_, ?_, Or.inl ?_⟩
    · unfold stringToDouble; dsimp only; exact ⟨f, rfl, rfl⟩
    · unfold errOccurred; dsimp only; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · unfold floatFromDouble; dsimp only; exact floatBitsInt_range f
    · refine ⟨[], 9, ?_, rfl⟩
      unfold floatFromDouble; dsimp only
      refine ⟨?_, rfl⟩
      rw [float_ofBits_floatBitsInt f]
      exact ⟨9, rfl, by decide, by decide, by decide, rfl⟩
  have hden : NewFloatLexemeByteDenotes pinnedEnv m1Alloc s t
      byteDocMem byteDocMem ScratchState.empty ScratchState.empty
      byteInline byteInline123 byteDocPtr 0 3 (.ok 9) := by
    right
    refine ⟨none, ScratchState.empty, byteDocMem, byteInline123, byteContent123,
      hsrc, ?_, byteDocMem_docContentAt, hcall, rfl, rfl, rfl⟩
    rw [byteDocMem_docSlice]
    rfl
  have hc := newFloatLexeme_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible byteDocMem_WF
    (scratchEmpty_WF_local byteDocMem) rfl
    (by intro k hk; simpa using byteDocMem_readable 3 (by decide) k hk)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) byteSampleNoErr_multiSafe hden
  rcases hc with ⟨_, hms, _, _, _⟩
  refine ⟨f, hden, hf, hms, ?_⟩
  change (byteSampleNoErr.alloc 9 (.float f)).owned = 9 :: byteSampleNoErr.owned
  rfl

theorem witness_newFloatLexeme_source_invalid :
    NewFloatLexemeByteDenotes pinnedEnv m1Alloc sampleInvocation
        (sampleInvocation.raise ⟨.value, "invalid", none, none⟩)
        Mem.empty Mem.empty ScratchState.empty ScratchState.empty
        byteInline byteInline0 byteDocPtr 0 0 (.error .pyError) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.raise ⟨.value, "invalid", none, none⟩) := by
  let s : Invocation := sampleInvocation
  let t : Invocation := s.raise ⟨.value, "invalid", none, none⟩
  have hsrc : cStringSource m1Alloc Mem.empty ScratchState.empty byteInline
      byteDocPtr 0 0 =
      .ok none ScratchState.empty Mem.empty byteInline0 ([0] : List UInt8) := by
    simpa [byteInline0] using
      cStringSource_len_zero_local m1Alloc Mem.empty byteInline byteDocPtr
  have hCA : CStringContentAt Mem.empty byteInline0 none byteDocPtr 0 0 := by
    simpa [byteInline0] using
      cStringContentAt_len_zero_local Mem.empty byteInline byteDocPtr
  have hfloatNone : floatOfDecimalBytes [0] = none := by
    simp [floatOfDecimalBytes, parseDecimalFloatList, cStringBytes,
      takeDigits, takeDigitsAux]
  have hcall : FloatLexemeByteCall pinnedEnv s none [0] (.error .pyError) t := by
    unfold FloatLexemeByteCall
    dsimp only
    rw [hfloatNone]
    dsimp only
    refine ⟨stringToDouble_pre_none_local pinnedEnv s, ?_⟩
    refine ⟨[], ⟨.value, "invalid", none, none⟩, t, 9, ?_, rfl, ?_, rfl, rfl⟩
    · unfold stringToDouble
      dsimp only
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · unfold errOccurred
      dsimp only
      exact ⟨rfl, Or.inr ⟨⟨.value, "invalid", none, none⟩, rfl, 9, rfl⟩⟩
  have hden : NewFloatLexemeByteDenotes pinnedEnv m1Alloc s t
      Mem.empty Mem.empty ScratchState.empty ScratchState.empty
      byteInline byteInline0 byteDocPtr 0 0 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, Mem.empty, byteInline0, [0],
      hsrc, ?_, hCA, hcall, rfl, rfl, rfl⟩
    simp [cStringDocSlice]
  have hc := newFloatLexeme_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible Mem.empty_WF
    (scratchEmpty_WF_local Mem.empty) rfl
    (by intro k hk; omega)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨hden, hms⟩

theorem witness_newFloatLexeme_source_cStringFail :
    NewFloatLexemeByteDenotes pinnedEnv byteNoAlloc sampleInvocation
        sampleInvocation byteLongDocMem byteLongDocMem
        ScratchState.empty ScratchState.empty byteInline byteInline
        byteDocPtr 0 256 (.error .noMemory) ∧
      Invocation.MultiSafe sampleSingletons sampleInvocation := by
  let s : Invocation := sampleInvocation
  have hscr : scratchEnsure byteNoAlloc byteLongDocMem ScratchState.empty 257 =
      .fail byteLongDocMem := by
    have hnot : ¬ (257 ≤ ScratchState.residentCap ScratchState.empty) := by decide
    have hg : growCapAux (257 + 1)
        (if ScratchState.empty.cap = 0 then scratchInlineCap else ScratchState.empty.cap) 257 =
        some 512 := by decide
    unfold scratchEnsure
    rw [if_neg hnot]
    dsimp only
    rw [hg]
    simp [byteNoAlloc]
  have hsrc : cStringSource byteNoAlloc byteLongDocMem ScratchState.empty
      byteInline byteDocPtr 0 256 =
      .fail byteLongDocMem ScratchState.empty byteInline := by
    unfold cStringSource
    rw [hscr]
  have hden : NewFloatLexemeByteDenotes pinnedEnv byteNoAlloc s s
      byteLongDocMem byteLongDocMem ScratchState.empty ScratchState.empty
      byteInline byteInline byteDocPtr 0 256 (.error .noMemory) := by
    left
    exact ⟨byteLongDocMem, ScratchState.empty, byteInline, hsrc,
      rfl, rfl, rfl, rfl, rfl⟩
  have hc := newFloatLexeme_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := byteNoAlloc) byteNoAlloc_admissible byteLongDocMem_WF
    (scratchEmpty_WF_local byteLongDocMem) rfl
    (by intro k hk; simpa using byteLongDocMem_readable 256 (by decide) k hk)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨hden, hms⟩

theorem witness_newFloatLexeme_source_preExistingError :
    NewFloatLexemeByteDenotes pinnedEnv m1Alloc sampleInvocation
        sampleInvocation byteZeroDocMem byteZeroDocMem
        ScratchState.empty ScratchState.empty byteInline byteInline0Digit
        byteDocPtr 0 1 (.error .pyError) ∧
      Invocation.MultiSafe sampleSingletons sampleInvocation := by
  obtain ⟨f, hf⟩ := byteZeroDocMem_float0
  let s : Invocation := sampleInvocation
  have hsrc : cStringSource m1Alloc byteZeroDocMem ScratchState.empty byteInline
      byteDocPtr 0 1 =
      .ok none ScratchState.empty byteZeroDocMem byteInline0Digit byteContent0 := by
    have h := cStringSource_inline_eq m1Alloc byteZeroDocMem byteInline byteDocPtr 0 1
      (by decide)
    simpa [byteInline0Digit, byteContent0, byteZeroDocMem_docSlice] using h
  have hCA : CStringContentAt byteZeroDocMem byteInline0Digit none byteDocPtr 0 1 := by
    have h := cStringContentAt_inline_self_local byteZeroDocMem byteInline byteDocPtr 0 1
    simpa [byteInline0Digit, byteContent0, byteZeroDocMem_docSlice] using h
  have hcall : FloatLexemeByteCall pinnedEnv s none byteContent0 (.error .pyError) s := by
    unfold FloatLexemeByteCall
    dsimp only
    rw [hf]
    dsimp only
    refine ⟨stringToDouble_pre_none_local pinnedEnv s, Or.inl ?_⟩
    refine ⟨[], s, 9, ?_, ?_, rfl, rfl⟩
    · unfold stringToDouble
      dsimp only
      exact ⟨f, rfl, rfl⟩
    · unfold errOccurred
      dsimp only
      exact ⟨rfl, Or.inr
        ⟨⟨.jsonDecode, "unexpectedByte", some 6, none⟩, rfl, 9, rfl⟩⟩
  have hden : NewFloatLexemeByteDenotes pinnedEnv m1Alloc s s
      byteZeroDocMem byteZeroDocMem ScratchState.empty ScratchState.empty
      byteInline byteInline0Digit byteDocPtr 0 1 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, byteZeroDocMem, byteInline0Digit,
      byteContent0, hsrc, ?_, hCA, hcall, rfl, rfl, rfl⟩
    rw [byteZeroDocMem_docSlice]
    rfl
  have hc := newFloatLexeme_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible byteZeroDocMem_WF
    (scratchEmpty_WF_local byteZeroDocMem) rfl
    (by intro k hk; simpa using byteZeroDocMem_readable 1 (by decide) k hk)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) sampleInvocation_multiSafe_byte hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨hden, hms⟩

theorem witness_newFloatLexeme_source_floatFailure :
    NewFloatLexemeByteDenotes pinnedEnv m1Alloc byteSampleNoErr
        (byteSampleNoErr.raise ⟨.memory, "float", none, none⟩)
        byteZeroDocMem byteZeroDocMem ScratchState.empty ScratchState.empty
        byteInline byteInline0Digit byteDocPtr 0 1 (.error .pyError) ∧
      Invocation.MultiSafe sampleSingletons
        (byteSampleNoErr.raise ⟨.memory, "float", none, none⟩) := by
  obtain ⟨f, hf⟩ := byteZeroDocMem_float0
  let s : Invocation := byteSampleNoErr
  let t : Invocation := s.raise ⟨.memory, "float", none, none⟩
  have hsrc : cStringSource m1Alloc byteZeroDocMem ScratchState.empty byteInline
      byteDocPtr 0 1 =
      .ok none ScratchState.empty byteZeroDocMem byteInline0Digit byteContent0 := by
    have h := cStringSource_inline_eq m1Alloc byteZeroDocMem byteInline byteDocPtr 0 1
      (by decide)
    simpa [byteInline0Digit, byteContent0, byteZeroDocMem_docSlice] using h
  have hCA : CStringContentAt byteZeroDocMem byteInline0Digit none byteDocPtr 0 1 := by
    have h := cStringContentAt_inline_self_local byteZeroDocMem byteInline byteDocPtr 0 1
    simpa [byteInline0Digit, byteContent0, byteZeroDocMem_docSlice] using h
  have hcall : FloatLexemeByteCall pinnedEnv s none byteContent0 (.error .pyError) t := by
    unfold FloatLexemeByteCall
    dsimp only
    rw [hf]
    dsimp only
    refine ⟨stringToDouble_pre_none_local pinnedEnv s, Or.inr ?_⟩
    refine ⟨[], s, ?_, ?_, ?_, Or.inr ?_⟩
    · unfold stringToDouble
      dsimp only
      exact ⟨f, rfl, rfl⟩
    · unfold errOccurred
      dsimp only
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · unfold floatFromDouble
      dsimp only
      exact floatBitsInt_range f
    · refine ⟨[], ⟨.memory, "float", none, none⟩, ?_, rfl, rfl, rfl⟩
      exact floatFromDouble_postErr_local pinnedEnv s f
  have hden : NewFloatLexemeByteDenotes pinnedEnv m1Alloc s t
      byteZeroDocMem byteZeroDocMem ScratchState.empty ScratchState.empty
      byteInline byteInline0Digit byteDocPtr 0 1 (.error .pyError) := by
    right
    refine ⟨none, ScratchState.empty, byteZeroDocMem, byteInline0Digit,
      byteContent0, hsrc, ?_, hCA, hcall, rfl, rfl, rfl⟩
    rw [byteZeroDocMem_docSlice]
    rfl
  have hc := newFloatLexeme_source_contract (S := sampleSingletons) (E := pinnedEnv)
    (A := m1Alloc) m1Alloc_admissible byteZeroDocMem_WF
    (scratchEmpty_WF_local byteZeroDocMem) rfl
    (by intro k hk; simpa using byteZeroDocMem_readable 1 (by decide) k hk)
    (by intro p hp; simp [ScratchState.empty] at hp)
    (by decide) byteSampleNoErr_multiSafe hden
  rcases hc with ⟨_, hms, _, _, _⟩
  exact ⟨hden, hms⟩

/-! ### `newUtf8String` witnesses -/

private def byteAsciiCell : Cell :=
  { gen := 0, extent := 8,
    bytes := fun i =>
      if i = 0 then 0x61 else if i = 1 then 0x62 else if i = 2 then 0x63 else 0,
    init := fun i => decide (i < 8), refs := 0, borrows := 0, owner := .cpython }

private def byteAsciiPtr : Ptr := ⟨⟨5, 0⟩, 0, 1, true, false⟩
private def byteAsciiMem : Mem := singleCellMem 5 byteAsciiCell
private def byteAsciiRaw : Int := ((Ptr.rawRepr byteAsciiPtr : Nat) : Int)

private theorem byteAsciiMem_WF : byteAsciiMem.WF :=
  singleCellMem_WF 5 byteAsciiCell rfl

private theorem byteAsciiMem_readable (len : Nat) (hlen : len ≤ 3) :
    ∀ k, k < len → byteAsciiPtr.Readable byteAsciiMem k :=
  readable_of_prefix (c := byteAsciiCell) (extent := 8)
    (by simp [byteAsciiMem, singleCellMem, byteAsciiPtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) (by omega)

private theorem byteAsciiMem_m1Bytes :
    (List.range 3).map (fun k => memByte byteAsciiMem byteAsciiPtr
        (byteAsciiPtr.offset + k * byteAsciiPtr.width)) =
      [0x61, 0x62, 0x63] := by
  decide

private def byteMultibyteCell : Cell :=
  { gen := 0, extent := 4,
    bytes := fun i => if i = 0 then 0xC2 else if i = 1 then 0xA3 else 0,
    init := fun i => decide (i < 4), refs := 0, borrows := 0, owner := .cpython }

private def byteMultibytePtr : Ptr := ⟨⟨6, 0⟩, 0, 1, true, false⟩
private def byteMultibyteMem : Mem := singleCellMem 6 byteMultibyteCell
private def byteMultibyteRaw : Int := ((Ptr.rawRepr byteMultibytePtr : Nat) : Int)

private theorem byteMultibyteMem_WF : byteMultibyteMem.WF :=
  singleCellMem_WF 6 byteMultibyteCell rfl

private theorem byteMultibyteMem_readable (len : Nat) (hlen : len ≤ 2) :
    ∀ k, k < len → byteMultibytePtr.Readable byteMultibyteMem k :=
  readable_of_prefix (c := byteMultibyteCell) (extent := 4)
    (by simp [byteMultibyteMem, singleCellMem, byteMultibytePtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) (by omega)

private theorem byteMultibyteMem_m1Bytes :
    (List.range 2).map (fun k => memByte byteMultibyteMem byteMultibytePtr
        (byteMultibytePtr.offset + k * byteMultibytePtr.width)) =
      [0xC2, 0xA3] := by
  decide

private def byteInvalidCell : Cell :=
  { gen := 0, extent := 2,
    bytes := fun i => if i = 0 then 0xFF else 0,
    init := fun i => decide (i < 2), refs := 0, borrows := 0, owner := .cpython }

private def byteInvalidPtr : Ptr := ⟨⟨4, 0⟩, 0, 1, true, false⟩
private def byteInvalidMem : Mem := singleCellMem 4 byteInvalidCell
private def byteInvalidRaw : Int := ((Ptr.rawRepr byteInvalidPtr : Nat) : Int)

private theorem byteInvalidMem_WF : byteInvalidMem.WF :=
  singleCellMem_WF 4 byteInvalidCell rfl

private theorem byteInvalidMem_readable (len : Nat) (hlen : len ≤ 1) :
    ∀ k, k < len → byteInvalidPtr.Readable byteInvalidMem k :=
  readable_of_prefix (c := byteInvalidCell) (extent := 2)
    (by simp [byteInvalidMem, singleCellMem, byteInvalidPtr]) rfl rfl rfl rfl
    (fun i hi => decide_eq_true hi) (by omega)

private theorem byteInvalidMem_m1Bytes :
    (List.range 1).map (fun k => memByte byteInvalidMem byteInvalidPtr
        (byteInvalidPtr.offset + k * byteInvalidPtr.width)) =
      [0xFF] := by
  decide

theorem witness_newUtf8String_source_ascii :
    let st : PyStr := ⟨.ascii, [0x61, 0x62, 0x63]⟩
    NewUtf8StringSourceDenotes pinnedEnv sampleInvocation
        (sampleInvocation.alloc 9 (.str st)) byteAsciiMem byteAsciiPtr 3 (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.str st)) ∧
      PyStr.fromUtf8List ((List.range 3).map (fun k =>
          memByte byteAsciiMem byteAsciiPtr
            (byteAsciiPtr.offset + k * byteAsciiPtr.width))) = some st ∧
      st.wellFormed ∧ st.scalarOnly ∧
      (sampleInvocation.alloc 9 (.str st)).owned = 9 :: sampleInvocation.owned := by
  dsimp only
  let st : PyStr := ⟨.ascii, [0x61, 0x62, 0x63]⟩
  have hpre : (unicodeFromStringAndSize pinnedEnv).pre sampleInvocation
      [.num byteAsciiRaw, .num 3] := by
    unfold unicodeFromStringAndSize
    dsimp only
    exact ⟨by decide, by decide⟩
  have hslice : (memByteOracle byteAsciiMem byteAsciiPtr).slice byteAsciiRaw 3 =
      [0x61, 0x62, 0x63] := by
    rw [memByteOracle_slice_eq]
    exact byteAsciiMem_m1Bytes
  have hfrom : PyStr.fromUtf8List
      ((memByteOracle byteAsciiMem byteAsciiPtr).slice byteAsciiRaw 3) = some st := by
    rw [hslice]
    simpa [st] using (witness_newUtf8String_ascii).2
  have hdenByte : NewUtf8StringByteDenotes pinnedEnv
      (memByteOracle byteAsciiMem byteAsciiPtr) sampleInvocation byteAsciiRaw 3
      (.newRef 9) (sampleInvocation.alloc 9 (.str st)) := by
    unfold NewUtf8StringByteDenotes UnicodeFromStringAndSizeBytes
    refine ⟨hpre, ?_⟩
    have htoNat : ((3 : Int)).toNat = 3 := by decide
    rw [htoNat, hfrom]
    dsimp only
    refine ⟨9, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide, rfl⟩
  have hsource : NewUtf8StringSourceDenotes pinnedEnv sampleInvocation
      (sampleInvocation.alloc 9 (.str st)) byteAsciiMem byteAsciiPtr 3 (.ok 9) := by
    refine ⟨byteAsciiMem_WF, rfl, rfl, byteAsciiMem_readable 3 (by decide),
      byteAsciiRaw, 3, .newRef 9, rfl,
      by decide, rfl, by decide, hdenByte,
      Or.inl ⟨9, rfl, rfl⟩⟩
  have hc := newUtf8String_source_contract (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe_byte hsource
  rcases hc with ⟨hms, _⟩
  have hm1 : PyStr.fromUtf8List ((List.range 3).map (fun k =>
      memByte byteAsciiMem byteAsciiPtr
        (byteAsciiPtr.offset + k * byteAsciiPtr.width))) = some st := by
    rw [byteAsciiMem_m1Bytes]
    simpa [st] using (witness_newUtf8String_ascii).2
  refine ⟨hsource, hms, hm1, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl

theorem witness_newUtf8String_source_multibyte :
    let st : PyStr := ⟨.latin1, [0xA3]⟩
    NewUtf8StringSourceDenotes pinnedEnv sampleInvocation
        (sampleInvocation.alloc 9 (.str st))
        byteMultibyteMem byteMultibytePtr 2 (.ok 9) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.alloc 9 (.str st)) ∧
      PyStr.fromUtf8List ((List.range 2).map (fun k =>
          memByte byteMultibyteMem byteMultibytePtr
            (byteMultibytePtr.offset + k * byteMultibytePtr.width))) = some st ∧
      st.wellFormed ∧ st.scalarOnly ∧
      (sampleInvocation.alloc 9 (.str st)).owned = 9 :: sampleInvocation.owned := by
  dsimp only
  let st : PyStr := ⟨.latin1, [0xA3]⟩
  have hpre : (unicodeFromStringAndSize pinnedEnv).pre sampleInvocation
      [.num byteMultibyteRaw, .num 2] := by
    unfold unicodeFromStringAndSize
    dsimp only
    exact ⟨by decide, by decide⟩
  have hslice : (memByteOracle byteMultibyteMem byteMultibytePtr).slice
      byteMultibyteRaw 2 = [0xC2, 0xA3] := by
    rw [memByteOracle_slice_eq]
    exact byteMultibyteMem_m1Bytes
  have hfrom : PyStr.fromUtf8List
      ((memByteOracle byteMultibyteMem byteMultibytePtr).slice
        byteMultibyteRaw 2) = some st := by
    rw [hslice]
    simpa [st] using witness_fromUtf8List_two_byte
  have hdenByte : NewUtf8StringByteDenotes pinnedEnv
      (memByteOracle byteMultibyteMem byteMultibytePtr) sampleInvocation
      byteMultibyteRaw 2 (.newRef 9) (sampleInvocation.alloc 9 (.str st)) := by
    unfold NewUtf8StringByteDenotes UnicodeFromStringAndSizeBytes
    refine ⟨hpre, ?_⟩
    have htoNat : ((2 : Int)).toNat = 2 := by decide
    rw [htoNat, hfrom]
    dsimp only
    refine ⟨9, rfl, by decide, by decide, by decide,
      by decide, by decide, by decide, rfl⟩
  have hsource : NewUtf8StringSourceDenotes pinnedEnv sampleInvocation
      (sampleInvocation.alloc 9 (.str st))
      byteMultibyteMem byteMultibytePtr 2 (.ok 9) := by
    refine ⟨byteMultibyteMem_WF, rfl, rfl,
      byteMultibyteMem_readable 2 (by decide),
      byteMultibyteRaw, 2, .newRef 9, rfl,
      by decide, rfl, by decide, hdenByte,
      Or.inl ⟨9, rfl, rfl⟩⟩
  have hc := newUtf8String_source_contract (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe_byte hsource
  rcases hc with ⟨hms, _⟩
  have hm1 : PyStr.fromUtf8List ((List.range 2).map (fun k =>
      memByte byteMultibyteMem byteMultibytePtr
        (byteMultibytePtr.offset + k * byteMultibytePtr.width))) = some st := by
    rw [byteMultibyteMem_m1Bytes]
    simpa [st] using witness_fromUtf8List_two_byte
  refine ⟨hsource, hms, hm1, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl

theorem witness_newUtf8String_source_invalid :
    NewUtf8StringSourceDenotes pinnedEnv sampleInvocation
        (sampleInvocation.raise ⟨.value, "decode", none, none⟩)
        byteInvalidMem byteInvalidPtr 1 (.error .pyError) ∧
      Invocation.MultiSafe sampleSingletons
        (sampleInvocation.raise ⟨.value, "decode", none, none⟩) ∧
      PyStr.fromUtf8List ((List.range 1).map (fun k =>
          memByte byteInvalidMem byteInvalidPtr
            (byteInvalidPtr.offset + k * byteInvalidPtr.width))) = none := by
  have hpre : (unicodeFromStringAndSize pinnedEnv).pre sampleInvocation
      [.num byteInvalidRaw, .num 1] := by
    unfold unicodeFromStringAndSize
    dsimp only
    exact ⟨by decide, by decide⟩
  have hslice : (memByteOracle byteInvalidMem byteInvalidPtr).slice
      byteInvalidRaw 1 = [0xFF] := by
    rw [memByteOracle_slice_eq]
    exact byteInvalidMem_m1Bytes
  have hfrom : PyStr.fromUtf8List
      ((memByteOracle byteInvalidMem byteInvalidPtr).slice
        byteInvalidRaw 1) = none := by
    rw [hslice]
    exact witness_fromUtf8List_invalid
  have hdenByte : NewUtf8StringByteDenotes pinnedEnv
      (memByteOracle byteInvalidMem byteInvalidPtr) sampleInvocation
      byteInvalidRaw 1 .null
      (sampleInvocation.raise ⟨.value, "decode", none, none⟩) := by
    unfold NewUtf8StringByteDenotes UnicodeFromStringAndSizeBytes
    refine ⟨hpre, ?_⟩
    have htoNat : ((1 : Int)).toNat = 1 := by decide
    rw [htoNat, hfrom]
    dsimp only
    refine ⟨⟨.value, "decode", none, none⟩, rfl, rfl, rfl⟩
  have hsource : NewUtf8StringSourceDenotes pinnedEnv sampleInvocation
      (sampleInvocation.raise ⟨.value, "decode", none, none⟩)
      byteInvalidMem byteInvalidPtr 1 (.error .pyError) := by
    refine ⟨byteInvalidMem_WF, rfl, rfl,
      byteInvalidMem_readable 1 (by decide),
      byteInvalidRaw, 1, .null, rfl,
      by decide, rfl, by decide, hdenByte,
      Or.inr ⟨rfl, rfl⟩⟩
  have hc := newUtf8String_source_contract (S := sampleSingletons) (E := pinnedEnv)
    sampleInvocation_multiSafe_byte hsource
  rcases hc with ⟨hms, _⟩
  have hm1 : PyStr.fromUtf8List ((List.range 1).map (fun k =>
      memByte byteInvalidMem byteInvalidPtr
        (byteInvalidPtr.offset + k * byteInvalidPtr.width))) = none := by
    rw [byteInvalidMem_m1Bytes]
    exact witness_fromUtf8List_invalid
  exact ⟨hsource, hms, hm1⟩

/-! ## Axiom census -/

#print axioms builderByteSourcePins
#print axioms builderByteSourcePins_length
#print axioms memByteOracle
#print axioms memByteOracle_slice_eq
#print axioms newBigInt_source_contract
#print axioms newFloatLexeme_source_contract
#print axioms NewUtf8StringSourceDenotes
#print axioms newUtf8String_source_contract
#print axioms witness_newBigInt_source_success
#print axioms witness_newBigInt_source_success_heap
#print axioms witness_newBigInt_source_digitLimit
#print axioms witness_newBigInt_source_invalid
#print axioms witness_newBigInt_source_cStringFail
#print axioms witness_newFloatLexeme_source_success
#print axioms witness_newFloatLexeme_source_success_heap
#print axioms witness_newFloatLexeme_source_invalid
#print axioms witness_newFloatLexeme_source_cStringFail
#print axioms witness_newFloatLexeme_source_preExistingError
#print axioms witness_newFloatLexeme_source_floatFailure
#print axioms witness_newUtf8String_source_ascii
#print axioms witness_newUtf8String_source_multibyte
#print axioms witness_newUtf8String_source_invalid

end Zjson.MemoryBridge
