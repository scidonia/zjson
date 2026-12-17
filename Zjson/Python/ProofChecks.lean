/-
The checks for the P3 builder-path proof.  `#eval` verifies that every source
anchor of `selectedBody` occurs verbatim in the pinned Zig file; that is a
textual preflight for the by-inspection source relation, not a semantics of
Zig.  The blob and sha256 are verified out of band (`git hash-object`,
`sha256sum`) because this check reads the working file.  `#print axioms` is the
axiom census: the repository allows `propext`, `Classical.choice` and
`Quot.sound`, and no `sorryAx`.
-/
import Zjson.Python.BuilderPath

open Zjson.Python

/-- The anchored expressions that must occur in the selected body. -/
def sourceAnchors : List String :=
  [selectedBody.appendCall,
   selectedBody.callerRelease,
   selectedBody.dictSetCall,
   selectedBody.keyRelease,
   selectedBody.errdeferHead,
   selectedBody.errdeferOwned,
   selectedBody.errdeferRoot,
   selectedBody.errdeferFrames,
   selectedBody.errdeferKey,
   selectedBody.errdeferObj,
   selectedBody.closeFrame,
   selectedBody.closeAttach,
   selectedBody.closePop]

/-- Every nonempty anchor occurs at least once. -/
def anchorsPresent (source : String) : Bool :=
  sourceAnchors.all (fun (a : String) => a.length > 0 && (source.splitOn a).length > 1)

#eval do
  let source ← IO.FS.readFile selectedBody.path
  if anchorsPresent source then
    IO.println s!"P3 source anchors: all {sourceAnchors.length} occur in {selectedBody.path}"
  else
    let missing := sourceAnchors.filter
      (fun (a : String) => a.length == 0 || (source.splitOn a).length == 1)
    throw (IO.userError s!"P3 source anchors missing: {missing}")

#print axioms Heap.lookup_set_self
#print axioms Heap.lookup_set_ne
#print axioms listAt_set_self
#print axioms dictAt_set_self
#print axioms Heap.preserves_set_ne
#print axioms Heap.lookup_append_of_ne
#print axioms listAt_lookup
#print axioms dictAt_lookup
#print axioms dictAt_preserves
#print axioms ListAppendPre
#print axioms ListAppendEffect
#print axioms ListAppendFailsPre
#print axioms ListAppendFailureEffect
#print axioms append_success
#print axioms append_failure
#print axioms nested_append_success
#print axioms UnwindEffect
#print axioms unwind_nested
#print axioms unwind_document
#print axioms DictSetPre
#print axioms DictSetEffect
#print axioms DictSetFailureEffect
#print axioms dict_set_success
#print axioms dict_set_failure
#print axioms nested_append_then_dict_set_success
#print axioms injected_failure_after_child
#print axioms AllocPre
#print axioms AllocEffect
#print axioms AllocFailureEffect
#print axioms alloc_success
#print axioms alloc_failure
#print axioms CommitEffect
#print axioms document_success
#print axioms document_run_compose
