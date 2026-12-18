/-
# Explicit gaps and boundary assumptions

Every Z0 feature gap and reduction obstacle that prevents lowering the shipped
Zig modules, together with the CPython layout, allocator, and FFI trust
boundaries used by the refinement interface.
-/
import Zjson.ParserProof.FusedRefinement.Inventory
import Zjson.Theory.ZigSubset.MemoryModel

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.Core (AllocId)
open Zjson.Theory.ZigSubset.MemoryModel

inductive Z0Gap where
  | bitwiseAnd | bitwiseOr | shiftLeft | shiftRight
  | simdVector | simdSplat | simdReduce | simdBitCast | ctzZero
  | floatArithmetic | floatComparison | floatFormatting
  | stdModule | importDirective | exportDirective
  | intFromPtr | ptrFromInt
  | atomics | volatileAccess
  | anytype | comptimeTypeParam
  | externCall | variadicExtern | cconv | arbitraryPrecisionInt
  | taggedUnion | aggregateLayout
deriving Repr, DecidableEq

structure GapEvidence where
  gap : Z0Gap
  anchor : SourceAnchor
  note : String
deriving Repr, DecidableEq

def gapBitwiseAnd : GapEvidence :=
  ⟨.bitwiseAnd, bitwiseAndAnchor,
   "Z0 now has unsigned same-width bitwise-and in SourceClosure; Options.fromBits and isNoncharacter source slices are parsed, encoded and denote their models; signed bitwise and multiplication/widening remain unmodeled"⟩
def gapBitwiseOr : GapEvidence :=
  ⟨.bitwiseOr, bitwiseAndAnchor,
   "Z0 now has unsigned same-width bitwise-or in SourceClosure; Options.fromBits, isNoncharacter and specialMask source slices are parsed, encoded and denote their models; signed bitwise and multiplication/widening remain unmodeled"⟩
def gapShiftLeft : GapEvidence :=
  ⟨.shiftLeft, bitwiseAndAnchor,
   "Z0 now has unsigned same-width integer shifts with width-overflow faults in SourceClosure; shipped shift uses are source-encoded in the pinned slices (including Hex4/hex4At and NeLit)"⟩
def gapShiftRight : GapEvidence :=
  ⟨.shiftRight, bitwiseAndAnchor,
   "Z0 now has unsigned same-width integer shifts with width-overflow faults in SourceClosure; shipped shift uses are source-encoded in the pinned slices (including Hex4/hex4At and NeLit)"⟩
def gapSimdVector : GapEvidence :=
   ⟨.simdVector, simdAnchor, "Z0 now has partial lane-wise vector types in SourceClosure for comparisons/bitwise, @splat and boolean-vector @bitCast; specialMask, sink.hasNoncharByte and sink.numGrammar are source-encoded and denoted; single-element vector pointer dereference loads for u8 lanes are modeled, while indexed vector-pointer loads, vector memory stores and vector arithmetic remain unmodeled"⟩
def gapSimdSplat : GapEvidence :=
  ⟨.simdSplat, simdAnchor, "Z0 now has Builtin.splat for vector and fixed-array @splat in SourceClosure; specialMask is source-encoded and denoted and array @splat has a pinned evaluation witness; other SIMD forms remain unmodeled"⟩
def gapSimdReduce : GapEvidence :=
  ⟨.simdReduce, simdAnchor, "Z0 now has unsigned lane-wise vector @reduce(.Or, …) in SourceClosure; isAscii is source-encoded and denoted; other vector reductions remain unmodeled"⟩
def gapSimdBitCast : GapEvidence :=
   ⟨.simdBitCast, simdAnchor, "Z0 now has boolean-vector-to-same-width-unsigned-integer @bitCast in SourceClosure; specialMask and sink.numGrammar are source-encoded and denoted; other vector bitCasts remain unmodeled"⟩
def gapCtzZero : GapEvidence :=
   ⟨.ctzZero, simdAnchor, "Z0 now has scalar unsigned @ctz and @clz in SourceClosure for nonzero operands; @ctz(0) and @clz(0) fault .undefinedValue; vector @ctz and vector @clz remain unmodeled"⟩
def gapFloatArithmetic : GapEvidence :=
  ⟨.floatArithmetic, floatAnchor, "Z0 has no floating-point arithmetic"⟩
def gapFloatComparison : GapEvidence :=
  ⟨.floatComparison, floatAnchor, "Z0 has no floating-point comparison"⟩
def gapFloatFormatting : GapEvidence :=
  ⟨.floatFormatting, floatAnchor, "float formatting is outside Z0"⟩
def gapStdModule : GapEvidence :=
  ⟨.stdModule, stdAnchor, "Z0 has no std.* module semantics"⟩
def gapImportDirective : GapEvidence :=
  ⟨.importDirective, importAnchor, "Z0 has no @import module resolution"⟩
def gapExportDirective : GapEvidence :=
  ⟨.exportDirective, externAnchor, "Z0 now models @export entries as Program.exports metadata with C-ABI target checks and value-level symbol dispatch; machine C ABI/linker lowering of the exported symbol remains external"⟩
def gapIntFromPtr : GapEvidence :=
  ⟨.intFromPtr, intFromPtrAnchor,
    "Z0 core models pointer-to-usize @intFromPtr casts for source witnesses; this fused parser slice is not source-encoded"⟩
def gapPtrFromInt : GapEvidence :=
  ⟨.ptrFromInt, intFromPtrAnchor, "Z0 has no @ptrFromInt conversion"⟩
def gapAtomics : GapEvidence :=
  ⟨.atomics, atomicAnchor,
   "Z0 now models @atomicLoad/@atomicStore checked scalar-pointer accesses with validated memory-order tags; volatile access, general multi-threaded synchronization and other atomic forms remain unmodeled"⟩
def gapVolatileAccess : GapEvidence :=
  ⟨.volatileAccess, atomicAnchor, "Z0 has no volatile access semantics"⟩
def gapAnytype : GapEvidence :=
  ⟨.anytype, anytypeAnchor, "Z0 has no anytype parameters"⟩
def gapComptimeTypeParam : GapEvidence :=
  ⟨.comptimeTypeParam, comptimeAnchor, "Z0 has no comptime type parameters"⟩
def gapExternCall : GapEvidence :=
  ⟨.externCall, externAnchor, "extern calls are opaque ExternOracle entries"⟩
def gapVariadicExtern : GapEvidence :=
  ⟨.variadicExtern, externAnchor, "variadic externs are outside Z0 declarations"⟩
def gapCconv : GapEvidence :=
  ⟨.cconv, externAnchor, "Z0 now models callconv(.c) as function ABI metadata with C-ABI parameter and return checks; other C calling conventions and machine ABI lowering remain external"⟩
def gapArbitraryPrecisionInt : GapEvidence :=
  ⟨.arbitraryPrecisionInt, floatAnchor, "Z0 integers are fixed-width machine values"⟩
def gapTaggedUnion : GapEvidence :=
  ⟨.taggedUnion, aggregateAnchor, "tagged union layout is outside Z0"⟩
def gapAggregateLayout : GapEvidence :=
  ⟨.aggregateLayout, aggregateAnchor, "extern struct layout is a Program.layout assumption"⟩

def z0GapEvidence : List GapEvidence :=
  [gapBitwiseAnd, gapBitwiseOr, gapShiftLeft, gapShiftRight,
   gapSimdVector, gapSimdSplat, gapSimdReduce, gapSimdBitCast, gapCtzZero,
   gapFloatArithmetic, gapFloatComparison, gapFloatFormatting,
   gapStdModule, gapImportDirective, gapExportDirective,
   gapIntFromPtr, gapPtrFromInt, gapAtomics, gapVolatileAccess,
   gapAnytype, gapComptimeTypeParam, gapExternCall, gapVariadicExtern,
   gapCconv, gapArbitraryPrecisionInt, gapTaggedUnion, gapAggregateLayout]

def Z0GapCoverage : Prop :=
  ∀ g : Z0Gap, ∃ e ∈ z0GapEvidence, e.gap = g

theorem z0GapCoverage_holds : Z0GapCoverage := by
  intro g
  cases g with
  | bitwiseAnd => exact ⟨gapBitwiseAnd, by simp [z0GapEvidence], rfl⟩
  | bitwiseOr => exact ⟨gapBitwiseOr, by simp [z0GapEvidence], rfl⟩
  | shiftLeft => exact ⟨gapShiftLeft, by simp [z0GapEvidence], rfl⟩
  | shiftRight => exact ⟨gapShiftRight, by simp [z0GapEvidence], rfl⟩
  | simdVector => exact ⟨gapSimdVector, by simp [z0GapEvidence], rfl⟩
  | simdSplat => exact ⟨gapSimdSplat, by simp [z0GapEvidence], rfl⟩
  | simdReduce => exact ⟨gapSimdReduce, by simp [z0GapEvidence], rfl⟩
  | simdBitCast => exact ⟨gapSimdBitCast, by simp [z0GapEvidence], rfl⟩
  | ctzZero => exact ⟨gapCtzZero, by simp [z0GapEvidence], rfl⟩
  | floatArithmetic => exact ⟨gapFloatArithmetic, by simp [z0GapEvidence], rfl⟩
  | floatComparison => exact ⟨gapFloatComparison, by simp [z0GapEvidence], rfl⟩
  | floatFormatting => exact ⟨gapFloatFormatting, by simp [z0GapEvidence], rfl⟩
  | stdModule => exact ⟨gapStdModule, by simp [z0GapEvidence], rfl⟩
  | importDirective => exact ⟨gapImportDirective, by simp [z0GapEvidence], rfl⟩
  | exportDirective => exact ⟨gapExportDirective, by simp [z0GapEvidence], rfl⟩
  | intFromPtr => exact ⟨gapIntFromPtr, by simp [z0GapEvidence], rfl⟩
  | ptrFromInt => exact ⟨gapPtrFromInt, by simp [z0GapEvidence], rfl⟩
  | atomics => exact ⟨gapAtomics, by simp [z0GapEvidence], rfl⟩
  | volatileAccess => exact ⟨gapVolatileAccess, by simp [z0GapEvidence], rfl⟩
  | anytype => exact ⟨gapAnytype, by simp [z0GapEvidence], rfl⟩
  | comptimeTypeParam => exact ⟨gapComptimeTypeParam, by simp [z0GapEvidence], rfl⟩
  | externCall => exact ⟨gapExternCall, by simp [z0GapEvidence], rfl⟩
  | variadicExtern => exact ⟨gapVariadicExtern, by simp [z0GapEvidence], rfl⟩
  | cconv => exact ⟨gapCconv, by simp [z0GapEvidence], rfl⟩
  | arbitraryPrecisionInt => exact ⟨gapArbitraryPrecisionInt, by simp [z0GapEvidence], rfl⟩
  | taggedUnion => exact ⟨gapTaggedUnion, by simp [z0GapEvidence], rfl⟩
  | aggregateLayout => exact ⟨gapAggregateLayout, by simp [z0GapEvidence], rfl⟩

inductive ReductionObstacle where
  | noDecidableEqOutcome
  | noDecidableEqRunRes
  | programWfKernelReduction
  | noConcreteRunCompletion
deriving Repr, DecidableEq

structure ReductionEvidence where
  obstacle : ReductionObstacle
  anchor : SourceAnchor
  note : String
deriving Repr, DecidableEq

def reductionNoDecidableEqOutcome : ReductionEvidence :=
  ⟨.noDecidableEqOutcome,
   ⟨"Zjson/Theory/ZigSubset/Contract.lean", 30, 35, "Outcome"⟩,
   "Outcome derives Repr and BEq but not DecidableEq"⟩
def reductionNoDecidableEqRunRes : ReductionEvidence :=
  ⟨.noDecidableEqRunRes,
   ⟨"Zjson/Theory/ZigSubset/Semantics.lean", 93, 114, "RunRes"⟩,
   "RunRes, EvalRes, EvalArgsRes, and Exit have no DecidableEq"⟩
def reductionProgramWf : ReductionEvidence :=
  ⟨.programWfKernelReduction,
   ⟨"Zjson/Theory/ZigSubset/Syntax.lean", 1176, 1182, "Program.wf"⟩,
   "Program.wf reductions on concrete programs require transparent BEq Ty/Val and explicit unfolding; the encoded SourceClosure programs reduce their static checks under decide, while general closed reduction is not assumed"⟩
def reductionNoConcreteCompletion : ReductionEvidence :=
  ⟨.noConcreteRunCompletion,
   ⟨"Zjson/Theory/ZigSubset/Semantics.lean", 444, 445, "runTask 0"⟩,
   "no general closed concrete completion witness for a Z0 runTask is claimed; the SourceClosure modules prove specific fuel-32 (Options/isNoncharacter), fuel-63 (encoded predicates), and fuel-100 (Hex4/hex4At) completions by explicit unfolding lemmas"⟩

def reductionObstacles : List ReductionEvidence :=
  [reductionNoDecidableEqOutcome, reductionNoDecidableEqRunRes,
   reductionProgramWf, reductionNoConcreteCompletion]

def ReductionCoverage : Prop :=
  ∀ o : ReductionObstacle, ∃ e ∈ reductionObstacles, e.obstacle = o

theorem reductionCoverage_holds : ReductionCoverage := by
  intro o
  cases o with
  | noDecidableEqOutcome =>
      exact ⟨reductionNoDecidableEqOutcome, by simp [reductionObstacles], rfl⟩
  | noDecidableEqRunRes =>
      exact ⟨reductionNoDecidableEqRunRes, by simp [reductionObstacles], rfl⟩
  | programWfKernelReduction =>
      exact ⟨reductionProgramWf, by simp [reductionObstacles], rfl⟩
  | noConcreteRunCompletion =>
      exact ⟨reductionNoConcreteCompletion, by simp [reductionObstacles], rfl⟩

structure CPythonABIAssumptions where
  pyASCIIObjectBytes : Nat
  pyCompactUnicodeObjectBytes : Nat
  pyBufferBytes : Nat
  littleEndian : Bool
  pyASCIIObjectBytes_eq : pyASCIIObjectBytes = 40
  pyCompactUnicodeObjectBytes_eq : pyCompactUnicodeObjectBytes = 56
  pyBufferBytes_eq : pyBufferBytes = 80
  littleEndian_eq : littleEndian = true

def pinnedCPythonABI : CPythonABIAssumptions :=
  { pyASCIIObjectBytes := 40, pyCompactUnicodeObjectBytes := 56,
    pyBufferBytes := 80, littleEndian := true,
    pyASCIIObjectBytes_eq := rfl, pyCompactUnicodeObjectBytes_eq := rfl,
    pyBufferBytes_eq := rfl, littleEndian_eq := rfl }

structure AllocatorBoundary where
  malloc : Mem → Nat → Option (Ptr × Mem)
  free : Mem → Ptr → Option Mem

namespace AllocatorBoundary
def Admissible (A : AllocatorBoundary) : Prop :=
  (∀ m n p m', m.WF → A.malloc m n = some (p, m') →
    m'.WF ∧ ∃ c, m'.cells p.prov.id = some c ∧
      c.gen = p.prov.gen ∧ c.owner = .zig ∧ c.extent = n) ∧
  (∀ m p m', m.WF → A.free m p = some m' → m.free? p = .ok m')
end AllocatorBoundary

def absentAllocator : AllocatorBoundary :=
  { malloc := fun _ _ => none, free := fun _ _ => none }

theorem absentAllocator_admissible : absentAllocator.Admissible := by
  constructor
  · intro m n p m' hwf h
    simp [absentAllocator] at h
  · intro m p m' hwf h
    simp [absentAllocator] at h

def absentFFIBoundary : FFIBoundary :=
  { cpyAlloc := fun _ _ => none, cpyIncRef := fun _ _ => none,
    cpyDecRef := fun _ _ => none, exposeBuffer := fun _ _ _ => none,
    releaseBuffer := fun _ _ => none }

theorem absentFFIBoundary_admissible : FFIBoundary.Admissible absentFFIBoundary := by
  obtain ⟨hforeign, hborrowed⟩ := FFIBoundary.admissible_foreign absentFFIBoundary
  refine ⟨?_, ?_, ?_, ?_, ?_, hforeign, hborrowed⟩
  · intro m ext p m' hwf h
    simp [absentFFIBoundary] at h
  · intro m p m' hwf h
    simp [absentFFIBoundary] at h
  · intro m p m' hwf h
    simp [absentFFIBoundary] at h
  · intro m p len q m' hwf h
    simp [absentFFIBoundary] at h
  · intro m p m' hwf hbor h
    simp [absentFFIBoundary] at h

structure BoundaryAssumptions where
  ffi : FFIBoundary
  ffi_admissible : FFIBoundary.Admissible ffi
  allocator : AllocatorBoundary
  allocator_admissible : AllocatorBoundary.Admissible allocator
  abi : CPythonABIAssumptions

def emptyBoundaryAssumptions : BoundaryAssumptions :=
  { ffi := absentFFIBoundary,
    ffi_admissible := absentFFIBoundary_admissible,
    allocator := absentAllocator,
    allocator_admissible := absentAllocator_admissible,
    abi := pinnedCPythonABI }

def gapAnchorBoundsOK : Bool :=
  z0GapEvidence.all (fun e => decide (e.anchor.startLine ≤ e.anchor.endLine))

theorem gapAnchorBounds_holds :
    ∀ e ∈ z0GapEvidence, e.anchor.startLine ≤ e.anchor.endLine := by
  intro e he
  have h := List.all_eq_true.mp (by decide +kernel : gapAnchorBoundsOK = true) e he
  simpa using h

def reductionAnchorBoundsOK : Bool :=
  reductionObstacles.all (fun e => decide (e.anchor.startLine ≤ e.anchor.endLine))

theorem reductionAnchorBounds_holds :
    ∀ e ∈ reductionObstacles, e.anchor.startLine ≤ e.anchor.endLine := by
  intro e he
  have h := List.all_eq_true.mp (by decide +kernel : reductionAnchorBoundsOK = true) e he
  simpa using h

def AssumptionsManifest : Prop :=
  Z0GapCoverage ∧ ReductionCoverage ∧
  (∀ e ∈ z0GapEvidence, e.anchor.startLine ≤ e.anchor.endLine) ∧
  (∀ e ∈ reductionObstacles, e.anchor.startLine ≤ e.anchor.endLine)

theorem assumptionsManifest_holds : AssumptionsManifest :=
  ⟨z0GapCoverage_holds, reductionCoverage_holds,
   gapAnchorBounds_holds, reductionAnchorBounds_holds⟩

theorem w_gap_bitwiseAnd :
    ∃ e ∈ z0GapEvidence, e.gap = .bitwiseAnd ∧ e.anchor = bitwiseAndAnchor :=
  ⟨gapBitwiseAnd, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_simd :
    ∃ e ∈ z0GapEvidence, e.gap = .simdVector ∧ e.anchor = simdAnchor :=
  ⟨gapSimdVector, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_float :
    ∃ e ∈ z0GapEvidence, e.gap = .floatArithmetic ∧ e.anchor = floatAnchor :=
  ⟨gapFloatArithmetic, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_std :
    ∃ e ∈ z0GapEvidence, e.gap = .stdModule ∧ e.anchor = stdAnchor :=
  ⟨gapStdModule, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_import :
    ∃ e ∈ z0GapEvidence, e.gap = .importDirective ∧ e.anchor = importAnchor :=
  ⟨gapImportDirective, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_intFromPtr :
    ∃ e ∈ z0GapEvidence, e.gap = .intFromPtr ∧ e.anchor = intFromPtrAnchor :=
  ⟨gapIntFromPtr, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_atomic :
    ∃ e ∈ z0GapEvidence, e.gap = .atomics ∧ e.anchor = atomicAnchor :=
  ⟨gapAtomics, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_comptime :
    ∃ e ∈ z0GapEvidence, e.gap = .comptimeTypeParam ∧ e.anchor = comptimeAnchor :=
  ⟨gapComptimeTypeParam, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_gap_extern :
    ∃ e ∈ z0GapEvidence, e.gap = .externCall ∧ e.anchor = externAnchor :=
  ⟨gapExternCall, by simp [z0GapEvidence], rfl, rfl⟩

theorem w_absent_boundaries :
    FFIBoundary.Admissible absentFFIBoundary ∧ AllocatorBoundary.Admissible absentAllocator :=
  ⟨absentFFIBoundary_admissible, absentAllocator_admissible⟩

theorem w_pinned_abi :
    pinnedCPythonABI.pyASCIIObjectBytes = 40 ∧
    pinnedCPythonABI.pyCompactUnicodeObjectBytes = 56 ∧
    pinnedCPythonABI.pyBufferBytes = 80 ∧
    pinnedCPythonABI.littleEndian = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end Zjson.ParserProof.FusedRefinement
