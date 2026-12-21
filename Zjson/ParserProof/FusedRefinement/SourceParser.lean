/-
# Parser source refinement and the exact unencoded wall

The source-encoded parser leaves have exact pinned source slices and Z0
denotations.  This module bundles those source-to-model facts: `isWs`,
`isDigit`, `isRunEnd`, and `isNoncharacter` denote the predicates used by the
fused parser model, the `specialMask` slice denotes the lane-wise vector mask
over a 32-byte block, the newly encoded `Hex4`/`hex4At` slice denotes the
source hex escape decoder table over four initialized bytes, and
`sink.hasNoncharByte` denotes the vector-block and scalar-tail byte scan over an
initialized document buffer, and `sink.numGrammar` denotes the 16-lane
digit-run probe and scalar number grammar over an initialized `n+16`-byte
buffer with `n+16 < 2^64`.  The fused parser's `digitRun` and `digitValue`
slices are source-encoded and denoted over the packed digit-run word and its
decoded value.

The shipped parser entry and the main parser methods remain walled outside Z0
denotation; `parserSourceWalls` names 8 parser-path slices (the fused
entry/parser methods and remaining sink entry slices; `walkBody`,
`stringValueAt` and `scalarAt` are closed by `SinkWalkClosure`, the four
`parseValueAt`/`objectLoop`/`arrayLoop`/`walk` slices by
`SinkWalkRecursiveClosure`, and `sink.valueAtToken` by `SinkValueAtTokenClosure`) with their
working-file anchors and blocking source forms or semantic walls.  The shipped
`Parser.literalAt`/`literalWord` are closed by `SourceClosure.ParserLiteralClosures`;
`Parser.parseLiteral`/`Parser.parseLiteralRun` by `SourceClosure.ParserMethodClosures`; `sink.Ctx`, `sink.sinkFail`, and `sink.materialize` by `SinkEntryClosures`; the fused `validUtf8` slice by `ValidUtf8SourceClosure`; the fused `materialize` adapter by `ParserEntryClosures` (with `SourceClosure.MaterializeClosure` and `SourceClosure.AbiExportClosure`). A slice can
syntax-encode in the source encoder and still remain walled when Z0 semantics
cannot express its boundary behavior.  The shipped `Parser.policyCheck` slice
is source-encoded with its mutable `nc`/`sur` locals lowered to heap-backed
pointer locals, and denotes the early return, the `llzig_body_scan` oracle
call, and the noncharacter refusal over the `TwScan` body model.  The
shipped `sink.neLit` slice is source-encoded and denoted over an initialized
eight-byte buffer and eight-byte `ei` target.  The shipped `sink.utf8TailComplete`,
`sink.rejectOf`, `isAscii`, and `shortUtf8` slices are source-encoded from their
pinned slices and denote their models over the `c_int` bit pattern or
initialized document buffers.  The
shipped `Parser.fail`/`Parser.failDepth`, `Parser.skipWs`, and `Parser.tailClose`
slices are source-encoded and marked by the pinned `Refusal` and `Parser`
plain-struct field layouts, which are externally supplied model facts rather
than source-derived ABI; `skipWs` advances the parser's stored byte index over
leading whitespace, `tailClose` returns at a closing quote or writes the
unexpected-end refusal through `Parser.fail`, and the `tiny_ext` `isRunEnd` and
`Tiny.skipWs` leaves are source-pinned and denoted over the shared table model
and the 24-byte `Tiny` layout.  The shipped
`sink.walkInvalid`/`sink.walkLimit` slices are source-encoded and
denoted over the `LoadsError` record layout, which is an externally supplied
x86-64 C ABI `LayoutTable` fact rather than derived from the struct
declaration.  No `RefinesSource` claim is made for the shipped parser entry.
-/
import Zjson.ParserProof.FusedRefinement.Assumptions
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.Hex4
import Zjson.Theory.ZigSubset.SourceClosure.PointerFields
import Zjson.Theory.ZigSubset.SourceClosure.ErrorFlow
import Zjson.Theory.ZigSubset.SourceClosure.PolicyCheck
import Zjson.Theory.ZigSubset.SourceClosure.NeLit
import Zjson.Theory.ZigSubset.SourceClosure.SpecialMask
import Zjson.Theory.ZigSubset.SourceClosure.HasNonchar
import Zjson.Theory.ZigSubset.SourceClosure.NumGrammar
import Zjson.Theory.ZigSubset.SourceClosure.ReduceOr
import Zjson.Theory.ZigSubset.SourceClosure.RejectOf
import Zjson.Theory.ZigSubset.SourceClosure.Utf8Tail
import Zjson.Theory.ZigSubset.SourceClosure.AsciiScan
import Zjson.Theory.ZigSubset.SourceClosure.ShortUtf8
import Zjson.Theory.ZigSubset.SourceClosure.WalkLeaves
import Zjson.Theory.ZigSubset.SourceClosure.SkipWs
import Zjson.Theory.ZigSubset.SourceClosure.TailClose
import Zjson.Theory.ZigSubset.SourceClosure.TinyParser
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures
import Zjson.ParserProof.FusedRefinement.ParserEntryClosures
import Zjson.ParserProof.FusedRefinement.ValidUtf8SourceClosure
import Zjson.ParserProof.ModelFused.Bytes
import Zjson.ParserProof.Core.Phases
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserMethods
import Zjson.ParserProof.FusedRefinement.SourceWalls.FusedEntry
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkEntry
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkWalk
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserMethodsMissing
import Zjson.ParserProof.FusedRefinement.SourceWalls.FusedEntryMissing
import Zjson.ParserProof.FusedRefinement.SourceWalls.SinkEntryMissing
import Zjson.ParserProof.FusedRefinement.SinkWalkClosure
import LeanLLVM.JSON.Bytes

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.Theory.ZigSubset
open Zjson.Theory.ZigSubset.SourceClosure

/-- The supported parser source subset: each pinned source slice is encoded by
the repository source encoder and its Z0 program denotes the model predicate
or source table operation. -/
theorem parserLeafSourceRefinement :
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isWsProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) ∧
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isDigitProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool
          (Zjson.ParserProof.ModelFused.isDigit (UInt8.ofNat c)))) ∧
    (∀ (b : UInt8),
      ∃ v st, runRaw isRunEndProgram ExternOracle.never 63
          [Val.scalar (.int false 8 b.toNat)] = .ok v st ∧
        v = .scalar (.bool
          (Zjson.ParserProof.ModelFused.isRunEnd b))) ∧
    (∀ (cp : Nat), cp < 2 ^ 32 →
      ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
          [Val.scalar (.int false 32 cp)] = .ok v st ∧
        v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter cp))) ∧
    (∀ (b0 b1 b2 b3 : UInt8),
      ∃ v st, call hex4AtProgram ExternOracle.never 100 hex4AtProgram.entry
          [hexArgVal] (hexStartState b0 b1 b2 b3) = .ok v st ∧
        v = .strct hex4Ty
          [("cp", .scalar (.int false 32 (hex4Cp b0 b1 b2 b3))),
           ("ok", .scalar (.bool (hex4Ok b0 b1 b2 b3)))]) :=
  ⟨fun c hc => isWs_program_denotation c hc,
   fun c hc => isDigit_program_denotation c hc,
   fun b => isRunEnd_program_denotation b,
   fun cp hcp => isNoncharacter_program_denotation cp hcp,
   fun b0 b1 b2 b3 => hex4At_program_denotation b0 b1 b2 b3⟩

/-- The two shipped sink error-writer slices denote their source bodies over
the externally supplied x86-64 C layout of `LoadsError`: each writes the three
scalar fields at offsets 0, 4, and 8 and returns its walk status. -/
theorem sinkWalkSourceRefinement :
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call sinkWalkProgram ExternOracle.never 100 0
          [.singlePtr walkErrPtr loadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkErrStartState = .ok v st ∧
        v = .scalar (.int true 32 1) ∧
        st = { initialState with heap := walkErrHeap 1 reason offset }) ∧
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call sinkWalkProgram ExternOracle.never 100 1
          [.singlePtr walkErrPtr loadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkErrStartState = .ok v st ∧
        v = .scalar (.int true 32 2) ∧
        st = { initialState with heap := walkErrHeap 2 reason offset }) :=
  ⟨walkInvalid_program_denotation, walkLimit_program_denotation⟩

/-- The two shipped parser error-flow slices denote their source bodies over
the externally supplied plain-struct field layouts of `Refusal` and `Parser`:
each writes the verdict record and returns `error.Refused`. -/
theorem parserErrorFlowSourceRefinement :
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call fusedErrorProgram ExternOracle.never 100 0
          [.singlePtr parserPtr parserTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          parserStartState = .ok v st ∧
        v = .err scanErrorTy refusedCode ∧
        st = { initialState with heap := parserFailHeap 0 reason offset }) ∧
    (∀ (offset : Nat), offset < 2 ^ 64 →
      ∃ v st, call fusedErrorProgram ExternOracle.never 100 1
          [.singlePtr parserPtr parserTy,
           .scalar (.int false 64 offset)]
          parserStartState = .ok v st ∧
        v = .err scanErrorTy refusedCode ∧
        st = { initialState with heap := parserFailHeap 1 18 offset }) :=
  ⟨fun reason offset hr ho => parserFail_program_denotation reason offset hr ho,
   fun offset ho => parserFailDepth_program_denotation offset ho⟩

/-- The shipped `Parser.policyCheck` slice denotes its source-encoded lowered
body: the early return on a high-byte-free body, the two `u64` out-parameters
lowered to heap-backed pointer locals passed to `llzig_body_scan`, and the
refusal through `Parser.fail` at `body_start + nc` when the scan reports a
noncharacter, or an implicit unit success return. The extern boundary is the
supplied `hscan` value at the exact call. -/
theorem policyCheckSourceRefinement
    (pbytes : Nat → UInt8) (n i0 body_start close : Nat) (body_high : Bool)
    (o : ExternOracle)
    (hn : n < 2 ^ 64) (hi0 : i0 < 2 ^ 64)
    (hbs : body_start < 2 ^ 64) (hcl : close < 2 ^ 64)
    (hle : body_start ≤ close) (hcln : close ≤ n)
    (hscan :
      o.call 1000
        [.manyPtr { docPtrDesc with offset := body_start } Ty.u8,
         .scalar (.int false 64 (close - body_start)),
         .singlePtr (policyCellPtr 2) Ty.u64,
         .singlePtr (policyCellPtr 3) Ty.u64]
        (policyCheckPreScanHeap pbytes n i0) =
      some (.ok
        (.scalar (.int false 32
          (Zjson.ParserProof.StringBytes.twBodyScan
            (policyCheckBody pbytes body_start close)).flags),
         policyCheckPostScanHeap pbytes n i0
           (Zjson.ParserProof.StringBytes.twBodyScan
             (policyCheckBody pbytes body_start close))))) :
    ∃ v st,
      call policyCheckProgram o 512 1
        [.singlePtr parserPtr parserTy,
         .scalar (.int false 64 body_start),
         .scalar (.int false 64 close),
         .scalar (.bool body_high)]
        (policyCheckStartState pbytes n i0) = .ok v st ∧
      (if body_high then
         let s := Zjson.ParserProof.StringBytes.twBodyScan
           (policyCheckBody pbytes body_start close)
         if s.nonchar then
           v = .err scanErrorTy refusedCode ∧
           st = { initialState with
             heap := policyCheckFailHeap pbytes n i0 body_start s,
             nextAlloc := 4 }
         else
           v = .ok scanErrorTy (.scalar .unit) ∧
           st = { initialState with
             heap := policyCheckPostScanHeap pbytes n i0 s,
             nextAlloc := 4 }
       else
         v = .ok scanErrorTy (.scalar .unit) ∧
         st = policyCheckStartState pbytes n i0) :=
  policyCheck_program_denotation pbytes n i0 body_start close body_high o
    hn hi0 hbs hcl hle hcln hscan

/-- The shipped `sink.neLit` slice denotes its source body over the initialized
eight-byte document buffer and eight-byte `ei` target, for `ln < 8`: it returns
whether the literal matched and writes the differing offset on refusal. -/
theorem neLitSourceRefinement (qbytes : Nat → UInt8) (n lit ln : Nat)
    (hn : n < 2 ^ 64) (hlit : lit < 2 ^ 64) (hln8 : ln < 8) :
    ∃ v st, call neLitProgram ExternOracle.never 500 0
        [neLitQVal, .scalar (.int false 64 n), .scalar (.int false 64 lit),
         .scalar (.int false 32 ln), neLitEiVal]
        (neLitStartState qbytes) = .ok v st ∧
      v = .scalar (.bool (neLitModel qbytes n lit ln).1) ∧
      st = { initialState with heap :=
        match (neLitModel qbytes n lit ln).2 with
        | none => neLitStartHeap qbytes
        | some w => neLitHeapWith qbytes w } :=
  neLit_program_denotation qbytes n lit ln hn hlit hln8

/-- The shipped `specialMask` slice denotes the lane-wise mask over a 32-byte
block, with lane 0 as bit 0 of the returned `u32`. -/
theorem specialMaskSourceRefinement (v : Nat → UInt8) :
    ∃ out st,
      runRaw specialMaskProgram ExternOracle.never 64 [specialMaskArg v] =
        .ok out st ∧
      out = .scalar (.int false 32 (specialMaskModel v)) ∧
      st = initialState :=
  specialMask_program_denotation v

/-- The shipped `sink.hasNoncharByte` slice denotes its source body over an
initialized document buffer of `n` bytes: it scans 32-byte blocks through a
vector load and the remaining bytes scalar-wise for `0xB7` or `0xBF`. -/
theorem hasNoncharByteSourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 32 < 2 ^ 64) :
    ∃ v st, call hasNoncharByteProgram ExternOracle.never (202 + n) 0
        [hovPVal, hovNVal n] (hovStartState pbytes n) = .ok v st ∧
      v = .scalar (.bool (hasNoncharByteModel pbytes n)) :=
  hasNoncharByte_program_denotation pbytes n hbound

/-- The shipped `sink.numGrammar` slice denotes its source body over an
initialized `n+16`-byte document buffer with `n+16 < 2^64`: it returns
acceptance or refusal and writes the offending index to the `u64` `errp`
target on refusal. -/
theorem numGrammarSourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 16 < 2 ^ 64) :
    ∃ v st,
      call numGrammarProgram ExternOracle.never (numGrammarFuel n) 0
          [numGrammarPVal pbytes n, numGrammarNVal n, numGrammarErrpVal]
          (numGrammarStartState pbytes n) = .ok v st ∧
      v = .scalar (.bool (numGrammarModel pbytes n).1) ∧
      st = { initialState with heap :=
        match (numGrammarModel pbytes n).2 with
        | none => numGrammarStartHeap pbytes n
        | some w => numGrammarErrpHeapWith pbytes n w } :=
  numGrammar_program_denotation pbytes n hbound

/-- The shipped `sink.rejectOf` slice denotes the source switch over the
signed 32-bit argument bit pattern. -/
theorem rejectOfSourceRefinement (r : Nat) (hr : r < 2 ^ 32) :
    ∃ v st, runRaw rejectOfProgram ExternOracle.never 64
        [Val.scalar (.int true 32 r)] = .ok v st ∧
      v = .scalar (.int false 64 (rejectOfModel r)) :=
  rejectOf_program_denotation r hr

/-- The shipped `sink.utf8TailComplete` slice denotes the source trailing
continuation-byte scan and completeness test over an initialized `n`-byte
document. -/
theorem utf8TailCompleteSourceRefinement
    (pbytes : Nat → UInt8) (n : Nat) (hn : n < 2 ^ 64) :
    ∃ v st,
      call utf8TailCompleteProgram ExternOracle.never 512 0
          [utf8TailPVal, utf8TailNVal n]
          (utf8TailStartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (utf8TailCompleteModel pbytes n)) :=
  utf8TailComplete_program_denotation pbytes n hn

/-- The shipped `isAscii` slice denotes the source block-vector and tail scan
over an initialized `n`-byte document with `n + 32 < 2^64`. -/
theorem isAsciiSourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 32 < 2 ^ 64) :
    ∃ v st,
      call isAsciiProgram ExternOracle.never (300 + n) 0
          [isAsciiPVal, isAsciiNVal n]
          (isAsciiStartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (isAsciiModel pbytes n)) :=
  isAscii_program_denotation pbytes n hbound

/-- The fused `shortUtf8` slice denotes strict UTF-8 validity over an
initialized `n`-byte document buffer with `n + 4 < 2^64`. -/
theorem shortUtf8SourceRefinement (pbytes : Nat → UInt8) (n : Nat)
    (hbound : n + 4 < 2 ^ 64) :
    ∃ v st,
      call shortUtf8Program ExternOracle.never (300 + n) 0
          [shortUtf8PVal, shortUtf8NVal n]
          (shortUtf8StartState pbytes n) = .ok v st ∧
        v = .scalar (.bool (shortUtf8Model pbytes n)) :=
  shortUtf8_program_denotation pbytes n hbound

/-- The shipped `Parser.skipWs` slice advances the parser's stored document
index over leading whitespace. -/
theorem skipWsSourceRefinement
    (pbytes : Nat → UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∃ v st, call skipWsProgram ExternOracle.never (skipWsFuel n) 1
        [.singlePtr parserPtr parserTy]
        (parserDocStartState pbytes n i0) = .ok v st ∧
      v = .scalar .unit ∧
      st = { initialState with heap := if i0 < n ∧ Zjson.ParserProof.Core.isWsSpace (pbytes i0).toNat then parserHeapWrite (parserDocHeap pbytes n i0) 0 16 (skipWsModel pbytes n i0) 8 else parserDocHeap pbytes n i0 } :=
  skipWs_program_denotation pbytes n i0 hn hi

/-- The shipped `Parser.tailClose` slice scans to a closing quote, skips an
escaped byte, and otherwise refuses with `reason_unexpected_end` through the
parser's refusal writer. -/
theorem tailCloseSourceRefinement
    (pbytes : Nat → UInt8) (n start i0 : Nat)
    (hn : n + 2 < 2 ^ 64) (hs : start < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∃ v st, call tailCloseProgram ExternOracle.never (tailCloseFuel n) 1
        [.singlePtr parserPtr parserTy,
          .scalar (.int false 64 start)]
        (parserDocStartState pbytes n i0) = .ok v st ∧
      (match tailCloseModel pbytes n start with
       | some j =>
           v = .ok tailCloseRetTy (.scalar (.int false 64 j)) ∧
           st = { initialState with heap := parserDocHeap pbytes n i0 }
       | none =>
           v = .err tailCloseRetTy refusedCode ∧
           st = { initialState with heap := tailCloseFailHeap pbytes n i0 }) :=
  tailClose_program_denotation pbytes n start i0 hn hs hi

/-- The bounded direct builder's `Tiny.skipWs` slice advances the stored index
over leading whitespace and writes the result back through the 24-byte `Tiny`
record. -/
theorem tinySkipWsSourceRefinement
    (pbytes : Nat → UInt8) (n i0 : Nat)
    (hn : n < 2 ^ 64) (hi : i0 < 2 ^ 64) :
    ∃ v st, call tinySkipWsProgram ExternOracle.never (skipWsFuel n) 1
        [.singlePtr parserPtr tinyTy]
        (tinyDocStartState pbytes n i0) = .ok v st ∧
      v = .scalar .unit ∧
      st = { initialState with heap := parserHeapWrite (tinyDocHeap pbytes n i0) 0 16 (skipWsModel pbytes n i0) 8 } :=
  tinySkipWs_program_denotation pbytes n i0 hn hi

/-- The bounded direct builder's self-contained leaf slices
(`python/src/zigolean_tiny_ext.zig:49-55,57-59,61-63`) encode to the shared Z0
leaf programs and denote the source predicates. The table-dependent
`token_end` initializer remains the existing walled comptime-table model;
the tiny `isRunEnd` slice uses the same `isRunEndProgram`. -/
theorem tinyParserLeafSourceRefinement :
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isWsProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) ∧
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isDigitProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool
          (Zjson.ParserProof.ModelFused.isDigit (UInt8.ofNat c)))) ∧
    (∀ (cp : Nat), cp < 2 ^ 32 →
      ∃ v st, runRaw isNoncharacterProgram ExternOracle.never 32
          [Val.scalar (.int false 32 cp)] = .ok v st ∧
        v = .scalar (.bool (LeanLLVM.JSON.IsNoncharacter cp))) ∧
    (∀ (b : UInt8),
      ∃ v st, runRaw isRunEndProgram ExternOracle.never 63
          [Val.scalar (.int false 8 b.toNat)] = .ok v st ∧
        v = .scalar (.bool
          (Zjson.ParserProof.ModelFused.isRunEnd b))) :=
  ⟨fun c hc => isWs_program_denotation c hc,
   fun c hc => isDigit_program_denotation c hc,
   fun cp hcp => isNoncharacter_program_denotation cp hcp,
   fun b => tinyIsRunEnd_program_denotation b⟩

/-- The retained walk's `isWs` and `walkInvalid`/`walkLimit` slices
(`python/src/zigolean_walk.zig:193-209`) denote the shared whitespace predicate
and the two refusal writers over the source-pinned `loads_error` record and an
externally supplied x86-64 C layout fact. -/
theorem walkLeafSourceRefinement :
    (∀ (c : Nat), c < 2 ^ 8 →
      ∃ v st, runRaw isWsProgram ExternOracle.never 63
          [Val.scalar (.int false 8 c)] = .ok v st ∧
        v = .scalar (.bool (Zjson.ParserProof.Core.isWsSpace c))) ∧
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call walkFileProgram ExternOracle.never 100 0
          [.singlePtr walkFilePtr walkFileLoadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkFileStartState = .ok v st ∧
        v = .scalar (.int true 32 1) ∧
        st = { initialState with heap := walkFileHeap 1 reason offset }) ∧
    (∀ (reason offset : Nat), reason < 2 ^ 32 → offset < 2 ^ 64 →
      ∃ v st, call walkFileProgram ExternOracle.never 100 1
          [.singlePtr walkFilePtr walkFileLoadsErrorTy,
           .scalar (.int true 32 reason),
           .scalar (.int false 64 offset)]
          walkFileStartState = .ok v st ∧
        v = .scalar (.int true 32 2) ∧
        st = { initialState with heap := walkFileHeap 2 reason offset }) :=
  ⟨fun c hc => isWs_program_denotation c hc,
   fun reason offset hr ho =>
     walkInvalidFile_program_denotation reason offset hr ho,
   fun reason offset hr ho =>
     walkLimitFile_program_denotation reason offset hr ho⟩

/-- The parser entry and method slices outside Z0 denotation, each with the
exact source anchor and the source or semantic blocker.  The aggregator keeps
the exact manifest order across the per-family modules in `SourceWalls/`. -/
def parserSourceWalls : List ParserSourceWall :=
  parserSourceWallsParserMethods ++
    parserSourceWallsFusedEntry ++
    parserSourceWallsSinkEntry ++
    parserSourceWallsSinkWalk

/-- The parser wall is non-empty and lists the 8 remaining shipped
parser-path slices named here. -/
theorem parserSourceWalls_nonempty : parserSourceWalls.length > 0 := by
  decide
theorem parserSourceWalls_count : parserSourceWalls.length = 8 := by
  decide

-- Every parser wall anchor occurs verbatim in its working file.
#eval do
  for w in parserSourceWalls do
    let src ← IO.FS.readFile w.source
    if w.lineAnchor.length == 0 || (src.splitOn w.lineAnchor).length ≤ 1 then
      throw (IO.userError s!"Parser source wall anchor missing: {w.source} :: {w.lineAnchor}")
  IO.println s!"Parser source walls: {parserSourceWalls.length} slices, all anchors present"

/-- The per-row residual feature census for the parser wall manifest, in
manifest order. -/
def parserSourceWallZ0Features : List (String × List String) :=
  parserSourceWallZ0FeaturesParserMethods ++
    parserSourceWallZ0FeaturesFusedEntry ++
    parserSourceWallZ0FeaturesSinkEntry ++
    parserSourceWallZ0FeaturesSinkWalk

theorem parserSourceWallZ0Features_cover :
    (parserSourceWallZ0Features.map Prod.fst) = parserSourceWalls.map (fun w => w.symbol) := by
  decide

theorem parserSourceWallZ0Features_count : parserSourceWallZ0Features.length = 8 := by
  decide

theorem parserSourceWallZ0Features_nonempty :
    parserSourceWallZ0Features.all (fun p => decide (0 < p.2.length)) = true := by
  decide

theorem parserSourceWalls_fields :
    parserSourceWalls.all (fun w => !w.symbol.isEmpty && !w.source.isEmpty &&
      !w.lineAnchor.isEmpty && decide (0 < w.startLine) &&
      decide (w.startLine ≤ w.endLine) && !w.blocker.isEmpty &&
      !w.reason.isEmpty) = true := by
  decide +kernel

theorem parserSourceWalls_coordinates :
    parserSourceWalls.map (fun w => (w.symbol, w.source, w.startLine, w.endLine)) =
      [("Parser.run", "python/src/zigolean_fused_ext.zig", 233, 240),
       ("Parser.parseValueHere", "python/src/zigolean_fused_ext.zig", 244, 269),
       ("Parser.parseArray", "python/src/zigolean_fused_ext.zig", 271, 336),
       ("Parser.parseObject", "python/src/zigolean_fused_ext.zig", 338, 441),
       ("Parser.parseString", "python/src/zigolean_fused_ext.zig", 659, 767),
       ("Parser.parseNumber", "python/src/zigolean_fused_ext.zig", 1215, 1231),
       ("materializeInner", "python/src/zigolean_fused_ext.zig", 1490, 1575),
       ("sink.materializeWith", "python/src/zigolean_sink.zig", 756, 934)] := by
  decide

theorem parserSourceWall_witness_parser_run :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "Parser.run"
        "python/src/zigolean_fused_ext.zig"
        "fn run(self: *Parser) ScanError!void {"
        "errorSetUnionSource" 233 240) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "Parser.run"
        ["full-parseString-source-adapter", "full-parseNumber-source-adapter",
         "DOM-push-policy-keycache-effects", "exact-refusal-ownership-semantics",
         "successful-DOM-construction-run-witness",
         "combined-document-invocation-payload-memory-image",
         "errorSetUnionSource"]) = true := by
  decide

theorem parserSourceWall_witness_parser_parseValueHere :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "Parser.parseValueHere"
        "python/src/zigolean_fused_ext.zig"
        "inline fn parseValueHere(self: *Parser, depth: u64) ScanError!void {"
        "methodReceiver" 244 269) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "Parser.parseValueHere"
        ["method-receiver-dispatch", "full-parseString-source-adapter",
         "full-parseNumber-source-adapter", "parseString-DOM-construction-push-keycache",
         "parseNumber-numeric-result-exact-refusal",
         "empty-frame-parseLiteralRun-source-path",
         "full-source-helper-run-witness"]) = true := by
  decide

theorem parserSourceWall_witness_parser_parseArray :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "Parser.parseArray"
        "python/src/zigolean_fused_ext.zig"
        "fn parseArray(self: *Parser, depth: u64) ScanError!void {"
        "methodReceiver" 271 336) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "Parser.parseArray"
        ["method-receiver-dispatch", "full-parseString-source-adapter",
         "full-parseNumber-source-adapter",
         "parseString-exact-error-keycache-ownership",
         "parseNumber-exact-error-keycache-ownership",
         "empty-frame-parseLiteralRun-source-path",
         "successful-array-DOM-push-root-witness"]) = true := by
  decide

theorem parserSourceWall_witness_parser_parseObject :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "Parser.parseObject"
        "python/src/zigolean_fused_ext.zig"
        "fn parseObject(self: *Parser, depth: u64) ScanError!void {"
        "methodReceiver" 338 441) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "Parser.parseObject"
        ["method-receiver-dispatch", "full-parseString-true-false-source-adapter",
         "full-parseNumber-source-adapter",
         "key-cache-lookup-remember-DOM-ownership", "exact-refusal-semantics",
         "empty-frame-parseLiteralRun-source-path",
         "successful-object-DOM-push-run-witness"]) = true := by
  decide

theorem parserSourceWall_witness_parser_parseString :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "Parser.parseString"
        "python/src/zigolean_fused_ext.zig"
        "inline fn parseString(self: *Parser, comptime cache_keys: bool) ScanError!void {"
        "comptime cache_keys: bool" 659 767) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "Parser.parseString"
        ["comptime-cache_keys-bool", "comptime-cache_keys-specialization",
         "parseString-full-source-model", "fastEscaped-source-model",
         "parseStringHigh-source-model", "parseEscapedStaged-source-model",
         "vector-32-byte-load-reduce-ctz-scan",
         "DOM-newAsciiString-newUnicodeKnown-newUnicodeFromCodes-construction",
         "pushBuilt-pushCached-composition", "key-cache-lookup-store-update",
         "policyCheck-noncharacter-composition",
         "Unicode-ownership-lifetime-composition",
         "combined-document-invocation-payload-memory-image",
         "exact-source-refusal-payloads",
         "high-escaped-cached-keycache-nonvacuity-witnesses"]) = true := by
  decide

theorem parserSourceWall_witness_parser_parseNumber :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "Parser.parseNumber"
        "python/src/zigolean_fused_ext.zig"
        "inline fn parseNumber(self: *Parser) ScanError!void {"
        "floatFormat" 1215 1231) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "Parser.parseNumber"
        ["floatFormat",
         "full-source-model-fastNumberAt-parseNumber-parseNumberGeneral-FastNumber",
         "pow10-pow10u-tables", "std-math-semantics",
         "floatFromInt-intFromFloat-primitive-lowering",
         "f64-arithmetic-and-comparison", "overflow-and-exp_big-branches",
         "byte-to-number-denotation-signed-unsigned-float-bigint-lexeme",
         "DOM-newSigned-newUnsigned-newFloat-newBigInt-newFloatLexeme-and-pushBuilt-composition",
         "exact-bad_number-refusal-payloads", "ownership-lifetime-threading",
         "integer-floating-bigint-lexeme-acceptance-refusal-witnesses"]) = true := by
  decide

theorem parserSourceWall_witness_fused_materializeInner :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "materializeInner"
        "python/src/zigolean_fused_ext.zig"
        "fn materializeInner(doc: [*]const u8, n: u64, out: *sink.Outcome) Fail!?*PyObject {"
        "pointerFieldWrite" 1490 1575) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "materializeInner"
        ["pointerFieldWrite", "error-union-catch-switch", "defer-snk-deinit",
         "optional-pointer-captures", "extern-call-zigolean_tiny_materialize",
         "extern-call-leanllvm_json_utf8-via-validUtf8",
         "dom-constructor-and-Fused-setup-deinit-finishValue-calls",
         "outcome-pointer-field-writes", "tiny-form-pre-scan-and-BOM-refusal",
         "whole-document-UTF8-recheck-refusal-mapping",
         "ownership-lifetime-of-snk-and-document"]) = true := by
  decide

theorem parserSourceWall_witness_sink_materializeWith :
    parserSourceWalls.any (fun w => parserSourceWallMatches w "sink.materializeWith"
        "python/src/zigolean_sink.zig"
        "pub fn materializeWith(comptime S: type, doc: [*]const u8, n: u64, out: *Outcome) Fail!?*PyObject {"
        "comptimeType" 756 934) = true ∧
      parserSourceWallZ0Features.any (fun p => featureRowMatches p "sink.materializeWith"
        ["comptimeType", "comptime-S-type-parameter", "anytype-sink-methods",
         "error-union-catch-optional-forms",
         "extern-calls-leanllvm_json_s1_masks-leanllvm_json_escape_list-leanllvm_json_entry_auto-leanllvm_json_utf8",
         "allocator-malloc-free-and-pointer-int-casts",
         "staged-region-layout-and-vector-block-loop",
         "Sink-init-deinit-walk-finishValue-source-composition",
         "refusal-status-mapping-and-ownership-lifetime"]) = true := by
  decide

private def findAnchorLineFrom? (lines : List String) (lineAnchor : String)
    (lineNo : Nat) : Option Nat :=
  match lines with
  | [] => none
  | line :: rest =>
      if lineAnchor.length > 0 && (line.splitOn lineAnchor).length > 1 then
        some lineNo
      else
        findAnchorLineFrom? rest lineAnchor (lineNo + 1)

private def findAnchorLine? (src lineAnchor : String) : Option Nat :=
  findAnchorLineFrom? (src.splitOn "\n") lineAnchor 1

-- Every parser wall anchor occurs verbatim at a line within its recorded range.
#eval do
  for w in parserSourceWalls do
    let src ← IO.FS.readFile w.source
    if w.symbol.isEmpty || w.source.isEmpty || w.lineAnchor.isEmpty ||
        w.startLine == 0 || w.endLine < w.startLine ||
        w.blocker.isEmpty || w.reason.isEmpty then
      throw (IO.userError
        s!"Parser source wall field/range mismatch: {w.symbol} in {w.source}")
    match findAnchorLine? src w.lineAnchor with
    | none =>
        throw (IO.userError
          s!"Parser source wall anchor missing: {w.source} :: {w.lineAnchor} (expected lines {w.startLine}-{w.endLine})")
    | some lineNo =>
        if lineNo < w.startLine || lineNo > w.endLine then
          throw (IO.userError
            s!"Parser source wall anchor out of range: {w.symbol} in {w.source} at line {lineNo}, expected {w.startLine}-{w.endLine}")
  IO.println s!"Parser source wall range check: {parserSourceWalls.length} slices, all fields valid and anchors within recorded ranges"

end Zjson.ParserProof.FusedRefinement
