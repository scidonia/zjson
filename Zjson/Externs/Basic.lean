/-
The five C helpers the pinned Lean-LLVM JSON walk links, recorded as data:
provenance pins, the scalar/pointer ABI vocabulary, and one `ExternDecl` per
symbol with its declaration and definition spans, both sha256s, mutability and
aliasing assumptions, fault class, trust label, and the exported entries that
call it.

Spans are source-line ranges in the pinned files, `start` inclusive and `stop`
exclusive (the convention `Zjson.Core.Span` gives for byte offsets). The
line-for-line provenance is recorded in `source-verification/pin.md`; the
sha256s carry the actual content agreement.
-/

import Zjson.Core.Span

namespace Zjson.Externs

open Zjson.Core

/-! ## Pins -/

/-- Commit of the pinned Lean-LLVM checkout that carries the walk and its C
helpers. -/
def pinCommit : String := "89250da2e85080b0c4aaa4a8da87fc96863eea6c"

/-- Path of the walk, relative to the pinned source root. -/
def pinWalkPath : String := "kernel/json/zig/walk.zig"

/-- sha256 of the walk. -/
def pinWalkSha256 : String :=
  "586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845"

/-- Path of the C helper translation unit, relative to the pinned source root. -/
def pinHelpersPath : String := "kernel/json/zig/c_helpers.c"

/-- sha256 of the C helper translation unit. -/
def pinHelpersSha256 : String :=
  "8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394"

/-- The transitive include and link-input files, `(path, sha256)` rows relative
to the pinned source root. The extraction has no `.git`, so these hashes prove
content agreement with the manifest, not commit identity. -/
def pinSupport : List (String × String) :=
  [ ("kernel/json/zig/walk.zig",
     "586c1711907b14525dffd7f5f7637f7f7df5a67ad7446ecab9907ea0a9416845")
  , ("kernel/json/zig/c_helpers.c",
     "8a347464952e60002fe9f646b64ae7a498a2bf266175b5b8880db1f8bcbe2394")
  , ("kernel/json/tape_bodyscan.h",
     "45576d3680a6900b61a1e61bcce4d2a1e964faea7799a8b9497dbbab10a5b0f8")
  , ("kernel/json/tape_sink.h",
     "9be4306ba1e25745800872e3bb6ee2f6f565d8a23866b7418b9c3677e9589aed")
  , ("kernel/json/stage2.c",
     "c598539c9e6a0b83ec4477cc1b4a8392f355fb2f6394557a8ba6ee025d6b9443")
  , ("kernel/json/stage2.h",
     "bf05956d5960969b03437d5cbe93f3d29d16def082235599f04f955e8f1f50cf")
  , ("kernel/json/escape.c",
     "3dda2c9f5b926681a93ca135c11b3f7f584c52a9ad69dd37b41b7793a4820834")
  , ("kernel/json/escape.h",
     "5c6fe0fa1de825b5da7258b1f0e7fa5d1358dc2dd538271f9f0e442cef1a8f17")
  , ("kernel/json/zig/walk_parity.zig",
     "e5d6bb3ead763b88095334595d1a1524b5da59d2f4572b1cc2fc12d3658316cd")
  , ("kernel/json/zig/walk_matched.zig",
     "0f1b2283ea244415e471ab2ffc5814ac01845df243f3e2b9636c1439290b44b5")
  ]

/-! ## Identifiers -/

/-- The five linked C helpers. -/
inductive ExternId where
  | stringBody
  | gapRecover
  | bodyScan
  | sourceOffset
  | validateBody
deriving DecidableEq, Repr

/-- The five exported Zig entry points of the walk. -/
inductive EntryId where
  | walkNopol
  | walkPol
  | walkValNopol
  | walkValPol
  | walkEmpty
deriving DecidableEq, Repr

/-! ## ABI vocabulary -/

/-- Scalar C types crossing the boundary. -/
inductive Scalar where
  | u8
  | u32
  | u64
  | cInt
  | cUInt
deriving DecidableEq, Repr

/-- Width in bytes. -/
def Scalar.width : Scalar → Nat
  | .u8 => 1
  | .u32 => 4
  | .u64 => 8
  | .cInt => 4
  | .cUInt => 4

/-- Natural alignment in bytes. -/
def Scalar.align : Scalar → Nat
  | .u8 => 1
  | .u32 => 4
  | .u64 => 8
  | .cInt => 4
  | .cUInt => 4

/-- Whether a pointer's pointee is read or written. -/
inductive Mutability where
  | readOnly
  | readWrite
deriving DecidableEq, Repr

/-- A C pointer: a pointee scalar and its mutability. No parameter is
`restrict`; disjointness is a precondition, not an ABI property. -/
structure PtrTy where
  pointee : Scalar
  mutability : Mutability
deriving Repr

/-- A parameter's type: a scalar by value or a pointer. -/
inductive ParamTy where
  | scalar (s : Scalar)
  | ptr (p : PtrTy)
deriving Repr

/-- A named parameter. -/
structure Param where
  name : String
  ty : ParamTy
deriving Repr

/-- The C calling convention. -/
inductive CallConv where
  | c
deriving DecidableEq, Repr

/-- A C function signature. `ret = none` is `void`; every parameter is a scalar
or a scalar pointer, so no struct or union crosses the boundary by value. -/
structure Signature where
  params : List Param
  ret : Option Scalar
  conv : CallConv
deriving Repr

/-! ## Trust and fault vocabulary -/

/-- Whether an extern body is only trusted or has been proved. -/
inductive BodyStatus where
  | trusted
  | proved
deriving DecidableEq, Repr

/-- Fault behaviour outside the stated precondition. -/
inductive FaultClass where
  | total
  | undefinedOutsidePre
deriving DecidableEq, Repr

/-- The fault facts recorded for an extern. On the stated preconditions every
helper here is total; outside them the behaviour is undefined. -/
structure Fault where
  allocates : Bool
  io : Bool
  aborts : Bool
  outsidePre : FaultClass
deriving Repr

/-! ## Records -/

/-- One linked extern. `bodyStatus` and `checkedBy` are separate so "checked on
defined cases" cannot be read as "proved". -/
structure ExternDecl where
  id : ExternId
  symbol : String
  declSpan : Span
  defSpan : Span
  declSha256 : String
  defSha256 : String
  sig : Signature
  reads : List String
  writes : List String
  aliasDisjoint : Bool
  aliasNote : String
  fault : Fault
  bodyStatus : BodyStatus
  checkedBy : String
  callers : List EntryId

/-- Metadata for the native check that exercises the contracts on defined
inputs. -/
structure NativeCheck where
  path : String
  harnessPath : String
  pinPath : String
  compilerEnv : String
  flags : List String
  controlFlag : String

/-! ## Declarations -/

private def scalarParam (name : String) (s : Scalar) : Param :=
  { name := name, ty := .scalar s }

private def ptrParam (name : String) (s : Scalar) (m : Mutability) : Param :=
  { name := name, ty := .ptr { pointee := s, mutability := m } }

private def pureFault : Fault :=
  { allocates := false, io := false, aborts := false,
    outsidePre := .undefinedOutsidePre }

/-- The native check's fixed metadata; the include directory is supplied at
build time from the pinned source root. -/
def nativeCheck : NativeCheck :=
  { path := "Zjson/Externs/checks/externs.sh"
    harnessPath := "Zjson/Externs/checks/harness.c"
    pinPath := "Zjson/Externs/checks/pins.tsv"
    compilerEnv := "CC"
    flags := ["-O3", "-march=x86-64-v3", "-mpclmul", "-std=gnu11", "-falign-loops=64", "-falign-functions=64"]
    controlFlag := "--control" }

/-- `llzig_string_body`: declaration `walk.zig:110-121`, definition
`c_helpers.c:37-58`. -/
def stringBodyDecl : ExternDecl :=
  { id := .stringBody
    symbol := "llzig_string_body"
    declSpan := ⟨110, 122⟩
    defSpan := ⟨37, 59⟩
    declSha256 := pinWalkSha256
    defSha256 := pinHelpersSha256
    sig :=
      { params :=
          [ ptrParam "base" .u8 .readOnly
          , scalarParam "n" .u64
          , ptrParam "p" .u8 .readOnly
          , scalarParam "len" .u64
          , ptrParam "dst" .u8 .readWrite
          , ptrParam "outn" .u64 .readWrite
          , ptrParam "xp" .u32 .readOnly
          , ptrParam "xj" .u64 .readWrite
          , scalarParam "nxp" .u64
          , ptrParam "err_off" .u64 .readWrite
          ]
        ret := some .cInt
        conv := .c }
    reads := ["base[0..n+31)", "xp[0..nxp)", "*xj"]
    writes := ["dst[0..len+64)", "*outn", "*xj", "*err_off"]
    aliasDisjoint := true
    aliasNote :=
      "dst disjoint from base and xp; outn, xj and err_off pairwise disjoint \
and outside dst, base and xp; the entries from the cursor to the first at or \
past close are this body's escape positions, in order."
    fault := pureFault
    bodyStatus := .trusted
    checkedBy := nativeCheck.path
    callers := [.walkNopol, .walkPol] }

/-- `llzig_gap_recover`: declaration `walk.zig:122-131`, definition
`c_helpers.c:65-90`. -/
def gapRecoverDecl : ExternDecl :=
  { id := .gapRecover
    symbol := "llzig_gap_recover"
    declSpan := ⟨122, 132⟩
    defSpan := ⟨65, 91⟩
    declSha256 := pinWalkSha256
    defSha256 := pinHelpersSha256
    sig :=
      { params :=
          [ ptrParam "b" .u8 .readOnly
          , scalarParam "n" .u64
          , ptrParam "ix" .u32 .readOnly
          , scalarParam "nix" .u64
          , scalarParam "k" .u64
          , scalarParam "pos" .u64
          , ptrParam "has_err" .cInt .readWrite
          , ptrParam "err_off" .u64 .readWrite
          ]
        ret := none
        conv := .c }
    reads := ["b[0..n)", "ix[k]"]
    writes := ["*has_err", "*err_off"]
    aliasDisjoint := true
    aliasNote :=
      "has_err and err_off disjoint from b and ix and from each other."
    fault := pureFault
    bodyStatus := .trusted
    checkedBy := nativeCheck.path
    callers := [.walkNopol, .walkPol, .walkValNopol, .walkValPol, .walkEmpty] }

/-- `llzig_body_scan`: declaration `walk.zig:132`, definition
`c_helpers.c:93-100`. -/
def bodyScanDecl : ExternDecl :=
  { id := .bodyScan
    symbol := "llzig_body_scan"
    declSpan := ⟨132, 133⟩
    defSpan := ⟨93, 101⟩
    declSha256 := pinWalkSha256
    defSha256 := pinHelpersSha256
    sig :=
      { params :=
          [ ptrParam "p" .u8 .readOnly
          , scalarParam "n" .u64
          , ptrParam "nc" .u64 .readWrite
          , ptrParam "sur" .u64 .readWrite
          ]
        ret := some .cUInt
        conv := .c }
    reads := ["p[0..n)"]
    writes := ["*nc", "*sur"]
    aliasDisjoint := true
    aliasNote := "nc and sur disjoint from p and from each other."
    fault := pureFault
    bodyStatus := .trusted
    checkedBy := nativeCheck.path
    callers := [.walkNopol, .walkPol, .walkValPol] }

/-- `llzig_source_offset`: declaration `walk.zig:133`, definition
`c_helpers.c:103-106`. -/
def sourceOffsetDecl : ExternDecl :=
  { id := .sourceOffset
    symbol := "llzig_source_offset"
    declSpan := ⟨133, 134⟩
    defSpan := ⟨103, 107⟩
    declSha256 := pinWalkSha256
    defSha256 := pinHelpersSha256
    sig :=
      { params :=
          [ ptrParam "b" .u8 .readOnly
          , scalarParam "quote" .u64
          , scalarParam "close" .u64
          , scalarParam "d" .u64
          ]
        ret := some .u64
        conv := .c }
    reads := ["b[quote+1..close)"]
    writes := []
    aliasDisjoint := false
    aliasNote := "No output cells; the body is read only."
    fault := pureFault
    bodyStatus := .trusted
    checkedBy := nativeCheck.path
    callers := [.walkNopol, .walkPol] }

/-- `llzig_validate_body`: declaration `walk.zig:134-143`, definition
`c_helpers.c:143-227`. -/
def validateBodyDecl : ExternDecl :=
  { id := .validateBody
    symbol := "llzig_validate_body"
    declSpan := ⟨134, 144⟩
    defSpan := ⟨143, 228⟩
    declSha256 := pinWalkSha256
    defSha256 := pinHelpersSha256
    sig :=
      { params :=
          [ ptrParam "win" .u8 .readOnly
          , scalarParam "quote" .u32
          , scalarParam "close" .u32
          , ptrParam "xp" .u32 .readOnly
          , ptrParam "xj" .u64 .readWrite
          , scalarParam "nxp" .u64
          , ptrParam "reason" .cInt .readWrite
          , ptrParam "off" .u64 .readWrite
          ]
        ret := some .cInt
        conv := .c }
    reads := ["win[quote+1..close)", "xp[0..nxp)", "*xj"]
    writes := ["*xj", "*reason", "*off"]
    aliasDisjoint := true
    aliasNote :=
      "xj is the caller's cursor cell, read at entry and written on both \
outcomes; xj, reason and off are pairwise disjoint and disjoint from win \
and xp."
    fault := pureFault
    bodyStatus := .trusted
    checkedBy := nativeCheck.path
    callers := [.walkValNopol, .walkValPol] }

/-- The five linked declarations. -/
def externDecls : List ExternDecl :=
  [stringBodyDecl, gapRecoverDecl, bodyScanDecl, sourceOffsetDecl,
   validateBodyDecl]

/-! ## Entry/extern matrix -/

/-- The exported symbol of each entry. -/
def entrySymbol : EntryId → String
  | .walkNopol => "leanllvm_json_zig_walk_nopol"
  | .walkPol => "leanllvm_json_zig_walk_pol"
  | .walkValNopol => "leanllvm_json_zig_walk_val_nopol"
  | .walkValPol => "leanllvm_json_zig_walk_val_pol"
  | .walkEmpty => "leanllvm_json_zig_walk_empty"

/-- The extern closure of each entry, in call order. -/
def entryExterns : EntryId → List ExternId
  | .walkNopol => [.stringBody, .bodyScan, .sourceOffset, .gapRecover]
  | .walkPol => [.stringBody, .bodyScan, .sourceOffset, .gapRecover]
  | .walkValNopol => [.validateBody, .gapRecover]
  | .walkValPol => [.validateBody, .bodyScan, .gapRecover]
  | .walkEmpty => [.gapRecover]

/-- Every entry, in the matrix's row order. -/
private def allEntries : List EntryId :=
  [.walkNopol, .walkPol, .walkValNopol, .walkValPol, .walkEmpty]

/-- The entries whose closure contains `e`. -/
private def computedCallers (e : ExternId) : List EntryId :=
  allEntries.filter (fun en => (entryExterns en).any (fun x => x == e))

/-! ## Structural guards -/

private def isSha256 (s : String) : Bool := s.length == 64

private def spanOrdered (s : Span) : Bool := decide (s.start < s.stop)

private def allDistinct [BEq α] : List α → Bool
  | [] => true
  | x :: rest => !(rest.any (fun y => x == y)) && allDistinct rest

private def symbolCount : Bool := externDecls.length == 5

private def distinctSymbols : Bool :=
  allDistinct (externDecls.map (fun d => d.symbol))

private def hashesWellFormed : Bool :=
  externDecls.all (fun d => isSha256 d.declSha256 && isSha256 d.defSha256)

private def spansOrdered : Bool :=
  externDecls.all (fun d => spanOrdered d.declSpan && spanOrdered d.defSpan)

private def hashesPinned : Bool :=
  externDecls.all (fun d =>
    d.declSha256 == pinWalkSha256 && d.defSha256 == pinHelpersSha256)

private def pinsSupported : Bool :=
  pinSupport.any (fun p => p.1 == pinWalkPath && p.2 == pinWalkSha256) &&
  pinSupport.any (fun p => p.1 == pinHelpersPath && p.2 == pinHelpersSha256)

private def callersConsistent : Bool :=
  externDecls.all (fun d => d.callers == computedCallers d.id)

#guard symbolCount
#guard distinctSymbols
#guard hashesWellFormed
#guard spansOrdered
#guard hashesPinned
#guard pinsSupported
#guard entryExterns .walkNopol == [.stringBody, .bodyScan, .sourceOffset, .gapRecover]
#guard entryExterns .walkPol == [.stringBody, .bodyScan, .sourceOffset, .gapRecover]
#guard entryExterns .walkValNopol == [.validateBody, .gapRecover]
#guard entryExterns .walkValPol == [.validateBody, .bodyScan, .gapRecover]
#guard entryExterns .walkEmpty == [.gapRecover]
#guard callersConsistent

end Zjson.Externs
