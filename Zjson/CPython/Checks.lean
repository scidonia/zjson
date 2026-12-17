/-
The non-triviality witnesses, the axiom census and the pinned observations for
the CPython object universe.

Each witness is a closed instance chosen so that every conjunct of its predicate
is non-vacuous: the heap carries a dict with two distinct string keys and a
shared live value, the invocation exercises owned, borrowed and exception
references, and the layout witnesses discharge the pinned bundle field by field.
The proofs are `by decide`; none is an axiom, a `native_decide` or a `sorry`.

The `#print axioms` block is the repository's required evidence that every
declaration depends only on `{propext, Classical.choice, Quot.sound}`.  The
`#eval` lines are observations that catch a drifting literal list or offset;
they are not proof obligations.
-/
import Zjson.CPython.Object
import Zjson.CPython.Heap
import Zjson.CPython.Layout
import Zjson.CPython.Contract

set_option autoImplicit false
-- The unfolded invariant conjunctions exceed the default instance-search size;
-- the option is local to this witness and census module.
set_option synthInstance.maxSize 4096

namespace Zjson.CPython

/-! ### Object payloads and key identity -/

def sampleLong : PyLong := { sign := .positive, digits := [12345] }
theorem witness_sampleLong : sampleLong.wellFormed := by decide

def sampleStr : PyStr := { kind := .ascii, codePoints := [0x61, 0x7A] }
theorem witness_sampleStr : sampleStr.wellFormed := by decide

def sampleBmpStr : PyStr := { kind := .bmp, codePoints := [0x2603] }
theorem witness_sampleBmpStr : sampleBmpStr.wellFormed := by decide

theorem witness_keyEqual_str :
    PyObject.keyEqual (.str { kind := .ascii, codePoints := [0x61] })
      (.str { kind := .ascii, codePoints := [0x61] }) := by decide

theorem witness_keyEqual_str_ne :
    ¬ PyObject.keyEqual (.str { kind := .ascii, codePoints := [0x61] })
      (.str { kind := .ascii, codePoints := [0x62] }) := by decide

theorem witness_keyEqual_tuple :
    ¬ PyObject.keyEqual (.tuple ([] : List ObjId)) (.tuple ([] : List ObjId)) := by decide

/-! ### Heap and invocation -/

@[reducible] def sampleSingletons : Singletons := { none := 0, true := 1, false := 2 }

@[reducible] def sampleHeap : Heap :=
  [ (0, { obj := .none, refcnt := 1, immortal := true }),
    (1, { obj := .bool true, refcnt := 1, immortal := true }),
    (2, { obj := .bool false, refcnt := 1, immortal := true }),
    (3, { obj := .list [1, 7], refcnt := 1, immortal := false }),
    (4, { obj := .str { kind := .ascii, codePoints := [0x61] }, refcnt := 1, immortal := false }),
    (5, { obj := .str { kind := .ascii, codePoints := [0x62] }, refcnt := 1, immortal := false }),
    (6, { obj := .str { kind := .ascii, codePoints := [0x76] }, refcnt := 2, immortal := false }),
    (7, { obj := .dict [(4, 6), (5, 6)], refcnt := 1, immortal := false }),
    (8, { obj := .int { sign := .positive, digits := [12345] }, refcnt := 1, immortal := false }) ]

theorem witness_sampleSingletons : sampleSingletons.Distinct := by decide

theorem witness_sampleHeap : Heap.WellFormed sampleSingletons sampleHeap := by decide

@[reducible] def sampleInvocation : Invocation :=
  { heap := sampleHeap, owned := [3], borrowed := [4],
    err := some { cls := .jsonDecode, message := "unexpectedByte",
                  value := some 6, traceback := none } }

theorem witness_sampleInvocation :
    Invocation.WellFormed sampleSingletons sampleInvocation := by decide

theorem witness_sampleInvariants :
    Invariants sampleSingletons sampleInvocation := by decide

/-! ### Layout and probes -/

theorem witness_pinnedLayout : CpythonLayout.pinned.Assumptions := by decide

def pinnedUnicodeProbe : UnicodeProbe :=
  { asciiDetected := true, asciiOffset := 40, unitsDetected := true, unitsOffset := 56 }
theorem witness_pinnedUnicodeProbe :
    pinnedUnicodeProbe.Consistent CpythonLayout.pinned.unicode := by decide

def pinnedLongProbe : LongProbe :=
  { zeroTag := 1, positiveTag := 8, negativeTag := 10,
    zeroDigit := 0, positiveDigit := 12345, negativeDigit := 12345 }
theorem witness_pinnedLongProbe :
    pinnedLongProbe.Consistent CpythonLayout.pinned.long := by decide

def sampleDictGate : DictTableGate :=
  { combined := true, kind := 1, log2IndexBytes := 3, nentries := 2, valuesPresent := false }
theorem witness_sampleDictGate :
    sampleDictGate.Accepts CpythonLayout.pinned.dict := by decide

theorem witness_pinnedBytes : CpythonLayout.pinned.bytes.Holds := by decide

/-! ### Surface shapes -/

def sampleListNew : ApiShape :=
  { name := "PyList_New", params := [param "n" .scalar], returns := .newRef }
theorem witness_sampleListNew : sampleListNew.WellFormed := by decide

theorem witness_sampleListNew_mem : sampleListNew ∈ usedSurface := by decide

/-- A shape label only, not a surface fact: `PyList_SetItem` is not declared by
the Zig sources and is not in `usedSurface` or `usedSymbols`.  The shape exists
to exercise the steal-on-error and weak-linkage conjuncts. -/
def sampleStealApi : ApiShape :=
  { name := "PyList_SetItem", params := [param "item" .stolen], returns := .scalar,
    mayRaise := true, stealsOnError := true, isWeak := true, isPrivate := true }
theorem witness_sampleStealApi : sampleStealApi.WellFormed := by decide

/-! ### Axiom census -/

#print axioms ObjId
#print axioms ObjKind
#print axioms ObjKind.typeName
#print axioms StrKind
#print axioms PyStr
#print axioms PyStr.wellFormedB
#print axioms PyStr.wellFormed
#print axioms PyStr.scalarOnlyB
#print axioms PyStr.scalarOnly
#print axioms LongSign
#print axioms PyLong
#print axioms PyLong.count
#print axioms PyLong.wellFormedB
#print axioms PyLong.wellFormed
#print axioms PyObject
#print axioms PyObject.kind
#print axioms PyObject.children
#print axioms PyObject.dictEntries
#print axioms PyObject.wellFormedB
#print axioms PyObject.wellFormed
#print axioms PyObject.keyEqualB
#print axioms PyObject.keyEqual
#print axioms HeapObject
#print axioms Heap
#print axioms Heap.lookup
#print axioms Heap.live
#print axioms Heap.objects
#print axioms Heap.edgeCount
#print axioms Heap.keyEqualB
#print axioms Heap.keyEqual
#print axioms Heap.keysDistinct
#print axioms Singletons
#print axioms Singletons.Distinct
#print axioms Heap.singletonShape
#print axioms singletonShapeDecidable
#print axioms Heap.WellFormed
#print axioms PyExcClass
#print axioms PyErr
#print axioms Invocation
#print axioms Invocation.owns
#print axioms Invocation.borrows
#print axioms Invocation.referenceCount
#print axioms Invocation.exceptionRefsLive
#print axioms exceptionRefsLiveDecidable
#print axioms Invocation.WellFormed
#print axioms TypeInvariant
#print axioms OwnershipInvariant
#print axioms BorrowInvariant
#print axioms Invariants
#print axioms PyObjectLayout
#print axioms PyObjectLayout.Assumptions
#print axioms PyVarObjectLayout
#print axioms PyVarObjectLayout.Assumptions
#print axioms PyFloatLayout
#print axioms PyFloatLayout.Assumptions
#print axioms PyLongLayout
#print axioms PyLongLayout.tagOf
#print axioms PyLongLayout.Assumptions
#print axioms LongProbe
#print axioms LongProbe.Consistent
#print axioms PyUnicodeLayout
#print axioms PyUnicodeLayout.Assumptions
#print axioms StrKind.ofMaxChar
#print axioms UnicodeReadMode
#print axioms UnicodeProbe
#print axioms UnicodeProbe.readMode
#print axioms UnicodeProbe.Consistent
#print axioms PySequenceLayout
#print axioms PySequenceLayout.Assumptions
#print axioms PyDictLayout
#print axioms PyDictLayout.Assumptions
#print axioms DictTableGate
#print axioms DictTableGate.Accepts
#print axioms PyBytesAssumptions
#print axioms PyBytesAssumptions.Holds
#print axioms CpythonLayout
#print axioms CpythonLayout.pinned
#print axioms CpythonLayout.Assumptions
#print axioms RefMode
#print axioms ReturnMode
#print axioms ParamShape
#print axioms ApiShape
#print axioms ApiShape.WellFormed
#print axioms CallResult
#print axioms CallContract
#print axioms param
#print axioms usedSymbols
#print axioms usedSurface
#print axioms sampleLong
#print axioms witness_sampleLong
#print axioms sampleStr
#print axioms witness_sampleStr
#print axioms sampleBmpStr
#print axioms witness_sampleBmpStr
#print axioms witness_keyEqual_str
#print axioms witness_keyEqual_str_ne
#print axioms witness_keyEqual_tuple
#print axioms sampleSingletons
#print axioms sampleHeap
#print axioms witness_sampleSingletons
#print axioms witness_sampleHeap
#print axioms sampleInvocation
#print axioms witness_sampleInvocation
#print axioms witness_sampleInvariants
#print axioms pinnedUnicodeProbe
#print axioms witness_pinnedUnicodeProbe
#print axioms pinnedLongProbe
#print axioms witness_pinnedLongProbe
#print axioms sampleDictGate
#print axioms witness_sampleDictGate
#print axioms witness_pinnedLayout
#print axioms witness_pinnedBytes
#print axioms sampleListNew
#print axioms witness_sampleListNew
#print axioms witness_sampleListNew_mem
#print axioms sampleStealApi
#print axioms witness_sampleStealApi

/-! ### Pinned observations -/

#eval usedSymbols.length
#eval usedSurface.length
#eval CpythonLayout.pinned.unicode.asciiDataOffset
#eval CpythonLayout.pinned.long.digitsOffset
#eval CpythonLayout.pinned.dict.dictPrefixSize

end Zjson.CPython
