/-
Source-pin metadata and anchor checks for `Fused.end` and the parser method
call sites `Parser.parseArray` / `Parser.parseObject` that invoke it.

The exact slice texts and file equality checks live in
`Zjson.MemoryBridge.FusedDomEndContracts` and
`Zjson.ParserProof.FusedRefinement.ParserSourceSlices`.  The theorems here pin
the row layout (which rows and line ranges are used) with `decide`, and the
elaboration-time `#eval` below checks the required anchor substrings inside the
stored slice texts, throwing `IO.userError` on a mismatch.
-/
import Zjson.MemoryBridge.FusedDomEndContracts
import Zjson.ParserProof.FusedRefinement.ParserSourceSlices

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

open Zjson.MemoryBridge

theorem fusedEndSourceSliceTexts_pinRows :
    fusedEndSourceSliceTexts.length = 2 ∧
      (fusedEndSourceSliceTexts.map (fun e => (e.2.2.1, e.2.2.2.1))) =
        [(1672, 1684), (1764, 1782)] := by
  decide

theorem parserSourceSlices_endCallSitePins :
    parserSourceSliceTexts.length = 12 ∧
      ((parserSourceSliceTexts.drop 8).take 2).map
        (fun e => (e.2.2.1, e.2.2.2.1)) = [(271, 336), (338, 441)] := by
  decide

private def pinContainsSubstr (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

private def pinSliceText (rows : List (String × String × Nat × Nat × String))
    (sym : String) : Option String :=
  match rows.find? (fun row => row.1 == sym) with
  | none => none
  | some row => some row.2.2.2.2

private def requireSliceText (rows : List (String × String × Nat × Nat × String))
    (sym : String) : IO String := do
  match pinSliceText rows sym with
  | some text => pure text
  | none => throw (IO.userError s!"missing pinned slice text for {sym}")

private def requireAnchors (sym text : String) (anchors : List String) : IO Unit := do
  for needle in anchors do
    if !pinContainsSubstr text needle then
      throw (IO.userError s!"missing source anchor in {sym}: {needle}")

#eval do
  let endText ← requireSliceText fusedEndSourceSliceTexts "Fused.end"
  requireAnchors "Fused.end" endText
    [ "inline fn end(self: *Fused, is_object: bool) Fail!void {"
    , "if (self.depth == 0) return error.BadTape;"
    , "if (frame.is_object != is_object) return error.BadTape;"
    , "if (count % 2 != 0) return error.BadTape;"
    , "value = self.dictSoft(frame.start, count / 2);"
    , "value = self.listSoft(frame.start, count);"
    , "if (value == null) self.releaseRange(frame.start, count);"
    , "try self.push(value);" ]
  let softText ← requireSliceText fusedEndSourceSliceTexts "Fused.listSoft_dictSoft"
  requireAnchors "Fused.listSoft_dictSoft" softText
    [ "inline fn listSoft"
    , "inline fn dictSoft"
    , "self.buildList(start, len)"
    , "self.buildDict(start, pairs)" ]
  let arrayText ← requireSliceText parserSourceSliceTexts "Parser.parseArray"
  requireAnchors "Parser.parseArray" arrayText
    [ "return self.snk.endArray();" ]
  let objectText ← requireSliceText parserSourceSliceTexts "Parser.parseObject"
  requireAnchors "Parser.parseObject" objectText
    [ "return self.snk.endObject();" ]
  IO.println
    s!"parser end source pins: {fusedEndSourceSliceTexts.length} fused rows, {parserSourceSliceTexts.length} parser rows, all anchors present"

end Zjson.ParserProof.FusedRefinement
