/-
The five extern call sites of the two extern-calling phases, with the split
between the phase-derived arithmetic and the call site's memory facts visible
in each structure's fields.

The memory, alignment, aliasing and window facts are never derived from
`PhaseState`; the only phase-derived facts are the arithmetic conjuncts the
phase contract itself states.

Each structure also carries the recorded `CallSite` row it is: membership in
`callSites`, its caller phase, and its callee, plus the line for the kinds with a
single instance. The multi-instance kinds leave the line as a field and the
per-phase assembly pins the three instances. A site establishes that it *is* a
recorded call; `Zjson.ParserProof.SourceModel` ties the recorded arguments and
memory to the pinned call. `BodyScanSite.nEq` is the source-span relation (line
319 and line 391's `form == 1` branch); the decoded instances (line 366 and line
391's else branch) carry `arg.n = outn` and are modelled there.
-/
import Zjson.ParserProof.Consume.Defs

namespace Zjson.ParserProof.Consume

open Zjson.Core
open Zjson.Externs
open Zjson.ParserProof.Core
open Zjson.Semantics.Model
open Zjson.Writer

/-! ## `walkBody` sites -/

/-- The `llzig_validate_body` call inside `walkBody`. The two equations bind the
recorded arguments to the phase's `quote`/`close`; the memory half is the call
site's, the `quote < close` fact is the phase's. The site carries the recorded
`walkBody` call at line `308`. -/
structure ValidateBodySite (i : BodyInput) : Type where
  mem : Mem
  arg : ValidateBodyArgs
  quoteEq : arg.quote = i.quote
  closeEq : arg.close = i.close
  call : CallSite
  callMem : call ∈ callSites
  callCaller : call.caller = "walkBody"
  callCallee : call.callee = "llzig_validate_body"
  callLine : call.line = 308
  memPre : ValidateBodyMemPre mem arg

theorem ValidateBodySite.contractPre {i : BodyInput} {s : PhaseState}
    (site : ValidateBodySite i) (hpre : walkBodyContract.pre i s) :
    ValidateBodyPre site.mem site.arg :=
  validateBody_pre_of (by rw [site.quoteEq, site.closeEq]; exact hpre.2.1) site.memPre

/-- The `llzig_body_scan` call inside `walkBody`; `BodyScanSite.nEq` is the
source-span relation (line 319 and line 391's `form == 1` branch); the decoded
instances (line 366 and line 391's else branch) carry `arg.n = outn` and are
modelled there. The site carries a recorded `walkBody` scan call;
its line is a field, and the assembly pins it to one of the three recorded
instances. -/
structure BodyScanSite (i : BodyInput) : Type where
  mem : Mem
  arg : BodyScanArgs
  nEq : arg.n = i.close - i.quote - 1
  call : CallSite
  callMem : call ∈ callSites
  callCaller : call.caller = "walkBody"
  callCallee : call.callee = "llzig_body_scan"
  line : Nat
  lineEq : call.line = line
  memPre : BodyScanMemPre mem arg

theorem BodyScanSite.contractPre {i : BodyInput} {s : PhaseState}
    (site : BodyScanSite i) (hpre : walkBodyContract.pre i s) :
    BodyScanPre site.mem site.arg :=
  bodyScan_pre_of site.memPre

/-- The `llzig_string_body` call inside `walkBody`. The three equations bind the
recorded arguments to the phase's `quote`, `close`, and input length; the
geometry half is the pinned call expression, and the memory half carries the
permissions, aliasing, and 32-bit window the call supplies. The site carries the
recorded `walkBody` `llzig_string_body` call at line `347`. -/
structure StringBodySite (i : BodyInput) : Type where
  mem : Mem
  arg : StringBodyArgs
  quoteEq : arg.quote = i.quote
  closeEq : arg.close = i.close
  nEq : arg.n = i.base.n
  geom : StringBodyGeomPre arg
  call : CallSite
  callMem : call ∈ callSites
  callCaller : call.caller = "walkBody"
  callCallee : call.callee = "llzig_string_body"
  callLine : call.line = 347
  memPre : StringBodyMemPre mem arg

theorem StringBodySite.contractPre {i : BodyInput} {s : PhaseState}
    (site : StringBodySite i) (hpre : walkBodyContract.pre i s) :
    StringBodyPre site.mem site.arg := by
  have hq : site.arg.quote < site.arg.close := by
    rw [site.quoteEq, site.closeEq]; exact hpre.2.1
  have hclose : i.close < i.base.n := hpre.2.2
  have hc : site.arg.close ≤ site.arg.n := by
    rw [site.closeEq, site.nEq]; omega
  exact stringBody_pre_of hq hc site.geom site.memPre

/-- The `llzig_source_offset` call inside `walkBody`. The site carries the
recorded `walkBody` call at line `373`. -/
structure SourceOffsetSite (i : BodyInput) : Type where
  mem : Mem
  arg : SourceOffsetArgs
  quoteEq : arg.quote = i.quote
  closeEq : arg.close = i.close
  nEq : arg.n = i.base.n
  call : CallSite
  callMem : call ∈ callSites
  callCaller : call.caller = "walkBody"
  callCallee : call.callee = "llzig_source_offset"
  callLine : call.line = 373
  memPre : SourceOffsetMemPre mem arg

theorem SourceOffsetSite.contractPre {i : BodyInput} {s : PhaseState}
    (site : SourceOffsetSite i) (hpre : walkBodyContract.pre i s) :
    SourceOffsetPre site.mem site.arg := by
  have hq : site.arg.quote < site.arg.close := by
    rw [site.quoteEq, site.closeEq]; exact hpre.2.1
  have hclose : i.close < i.base.n := hpre.2.2
  have hc : site.arg.close ≤ site.arg.n := by
    rw [site.closeEq, site.nEq]; omega
  exact sourceOffset_pre_of hq hc site.memPre

/-! ## The `scalarAt` site -/

/-- The `llzig_gap_recover` call inside `scalarAt`. `kLtNix` is the pinned
`~0` argument: the entry index is below the u64 maximum; `entryPre` is the
entry-array geometry, which the abstract state does not carry. The site carries a
recorded `scalarAt` gap-recovery call; its line is a field, and the assembly pins
it to one of the three recorded instances. -/
structure GapRecoverSite (i : ScalarInput) : Type where
  mem : Mem
  arg : GapRecoverArgs
  posEq : arg.pos = i.p
  nEq : arg.n = i.base.n
  kEq : arg.k = i.k
  ixLenEq : arg.ixLen = i.base.ep.length
  kLtNix : i.k < arg.nix
  entryPre : GapRecoverEntryPre mem arg
  call : CallSite
  callMem : call ∈ callSites
  callCaller : call.caller = "scalarAt"
  callCallee : call.callee = "llzig_gap_recover"
  line : Nat
  lineEq : call.line = line
  memPre : GapRecoverMemPre mem arg

theorem GapRecoverSite.contractPre {i : ScalarInput} {s : PhaseState}
    (site : GapRecoverSite i) (hpre : scalarAtContract.pre i s) :
    GapRecoverPre site.mem site.arg := by
  have hpos : site.arg.pos < site.arg.n := by
    rw [site.posEq, site.nEq]; exact hpre.2.1
  have hkl : site.arg.k < site.arg.ixLen := by
    rw [site.ixLenEq, site.kEq]; exact hpre.2.2.1
  have hnix : site.arg.k < site.arg.nix := by rw [site.kEq]; exact site.kLtNix
  exact gapRecover_pre_of hpos hnix hkl site.entryPre site.memPre

#print axioms ValidateBodySite.contractPre
#print axioms BodyScanSite.contractPre
#print axioms StringBodySite.contractPre
#print axioms SourceOffsetSite.contractPre
#print axioms GapRecoverSite.contractPre

end Zjson.ParserProof.Consume
