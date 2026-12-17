/-
Guards over the closed coverage vocabulary: the row order, the designated
codes, line computation, and the classification of the uncovered and
designated cases.
-/

import Zjson.JsonSurface.Coverage.Classify

namespace Zjson.JsonSurface.Coverage

open Zjson.JsonSurface.Syntax

/-! ## The row set: 47 rows, the spec's 31 present and 16 absent sets -/

#guard scanRowOrder.size == 47

#guard scanRowOrder.qsort (fun a b => a < b) ==
  Census.dedupSorted (Census.specAdmitted ++ Census.specAbsent)

#guard Census.specAdmitted.size == 31
#guard Census.specAbsent.size == 16

#guard Census.specAdmitted.all (fun r => !(Census.specAbsent.contains r))
#guard scanRowOrder.all (fun r =>
  Census.specAdmitted.contains r || Census.specAbsent.contains r)

/-! ## The designated codes: exactly the 16 absent rows, `?T` excluded -/

#guard Census.specAbsent.all (fun r => (codeOfRow r).isSome)
#guard Census.specAdmitted.all (fun r => (codeOfRow r).isNone)
#guard (codeOfRow "?T").isNone

#guard Census.specAbsent.filterMap codeOfRow == #[
  "E_ENUM", "E_UNION", "E_EXPORT", "E_NOALIAS", "E_FOR", "E_BREAK",
  "E_CONTINUE", "E_TRY", "E_SWITCH", "E_CATCH", "E_ORELSE", "E_DEFER",
  "E_ERRDEFER", "E_ALIGNCAST", "E_OPT_PTR", "E_OPT_SLICE"
]

#guard (scanRowOrder.filterMap codeOfRow).size == 16

/-! ## Lines are counted from the byte position -/

#guard lineOf "a\nbb\nc" 5 == 3

/-! ## Classification of the uncovered and designated cases -/

#guard (classifySource "x" "async fn f() void {}").uncoveredList ==
  #[⟨"async", 1, .uncovered "async"⟩]

#guard (classifySource "x" "fn f() void { @memset(x); }").uncoveredList ==
  #[⟨"@memset", 1, .uncovered "@memset"⟩]

#guard (classifySource "x" "fn f() void { switch }").uncoveredList.isEmpty

#guard (classifySource "x" "fn f() void { switch }").occurrences.any (fun o =>
  o.row == "switch" && o.line == 1 && o.kind == .designated "switch" "E_SWITCH")

/-! ## Items are classified independently -/

#guard (classifySource "x" "fn f() void { switch }\nasync fn g() void {}").uncoveredList ==
  #[⟨"async", 2, .uncovered "async"⟩]

#guard (classifySource "x" "fn f() void { switch }\nasync fn g() void {}").occurrences.any (fun o =>
  o.row == "switch" && o.line == 1 && o.kind == .designated "switch" "E_SWITCH")

end Zjson.JsonSurface.Coverage
