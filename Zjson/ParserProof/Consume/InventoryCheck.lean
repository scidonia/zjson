/-
The structural completeness of the extern call-site table: every recorded extern
call lies in one of the two extern-calling phases, each phase's recorded callee
sequence is the literal list stated below, and each phase's contract's extern
list is the literal list stated beside it. The distinct callees are visible from
those two lists; the statements take no deduplicated form, because the core
library of this toolchain has no `List.dedup` and the deduplicated relation is
not what the table records.
-/
import Zjson.ParserProof.Core.Phases

namespace Zjson.ParserProof.Consume

open Zjson.ParserProof.Core

/-- The five linked extern symbols the inventory records. -/
def externSymbols : List String := externs.map (fun d => d.name)

/-- Whether a callee name is one of the five linked externs. -/
def isExtern (s : String) : Bool := externSymbols.contains s

/-- The extern call sites the inventory records. -/
def externCallSites : List CallSite :=
  callSites.filter (fun c => isExtern c.callee)

/-- No extern call site lies outside the two extern-calling phases. -/
theorem extern_callers_covered :
    externCallSites.all (fun c => c.caller = "walkBody" ∨ c.caller = "scalarAt") = true := by
  decide

/-- The extern call sites are nine: six in `walkBody`, three in `scalarAt`. -/
theorem extern_site_count : externCallSites.length = 9 := by
  decide

/-- The recorded extern call sites of `walkBody`, in table order — six sites over
four distinct callees (`llzig_body_scan` at 319, 366 and 391) — and the contract's
extern list, which names each of the four once. The deduplicated callee sequence
is therefore exactly the contract list. -/
theorem walkBody_sites :
    (externCallSites.filter (fun c => c.caller = "walkBody")).map (fun c => c.callee)
        = ["llzig_validate_body", "llzig_body_scan", "llzig_string_body",
           "llzig_body_scan", "llzig_source_offset", "llzig_body_scan"] ∧
    walkBodyContract.externs
        = ["llzig_validate_body", "llzig_body_scan", "llzig_string_body",
           "llzig_source_offset"] := by
  decide

/-- `scalarAt`'s three recorded `llzig_gap_recover` sites and the contract's
one-element extern list. -/
theorem scalarAt_sites :
    (externCallSites.filter (fun c => c.caller = "scalarAt")).map (fun c => c.callee)
        = ["llzig_gap_recover", "llzig_gap_recover", "llzig_gap_recover"] ∧
    scalarAtContract.externs = ["llzig_gap_recover"] := by
  decide

/-- Every declared extern is claimed by at least one of the two contracts. -/
theorem extern_table_covered :
    externSymbols.all
      (fun n => n ∈ walkBodyContract.externs ∨ n ∈ scalarAtContract.externs) = true := by
  decide

#print axioms extern_callers_covered
#print axioms extern_site_count
#print axioms walkBody_sites
#print axioms scalarAt_sites
#print axioms extern_table_covered

end Zjson.ParserProof.Consume
