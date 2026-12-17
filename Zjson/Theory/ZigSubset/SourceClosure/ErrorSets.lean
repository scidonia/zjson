/-
Source elaboration and denotation of the shipped error-set declarations

* `dom` `Fail = error{ PyError, NoMemory, BadTape }`
* fused `ScanError = Fail || error{Refused}`
* dumps `EncodeError = error{ … }`

The exact declaration texts are pinned in `Encoded.lean` (`failDomSourceText`,
`scanErrorFusedSourceText`, `encodeErrorDumpsSourceText`), and the build-time
`#guard`s there check that the measured extended parser and source encoder
produce the expected error-set contexts. This module proves the pure
declaration-resolution relation on those source parts: named aliases preserve
their members' codes and inline `error{…}` constructors receive successive
fresh codes, so the resolved `ScanError` members are the model's
`errorNameTable` with `Refused` at code 3 and the `EncodeError` constructors
stand in declaration order.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Encoded

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Zjson.Theory.ZigSubset.SourceClosure

open Zjson.Theory.ZigSubset

private abbrev esSpan : Span := ⟨0, 100⟩
private abbrev esSurfSpan : Zjson.Surface.Span := ⟨0, 100⟩

private def emptyESctx : EncCtx :=
  { spans := { fnSpan := esSpan, paramSpan := esSpan, exprSpan := esSpan,
               topExprSpan := esSpan, stmtSpan := esSpan, blockSpan := esSpan } }

/-- The three constructors of `dom.Fail`, in declaration order. -/
def failDomMembers : List (String × Nat) :=
  [("PyError", 0), ("NoMemory", 1), ("BadTape", 2)]

/-- The twelve constructors of the shipped `EncodeError`, in declaration order. -/
def encodeErrorNames : List String :=
  ["NoMemory", "UnsupportedType", "NonStringKey", "NonStringKeyType",
   "IntKeyRange", "StrictInteger", "CircularReference", "DepthExceeded",
   "NonFiniteFloat", "UnbalancedContainer", "DefaultRecursionLimit",
   "TimeTzinfoSet"]

def encodeErrorMembers : List (String × Nat) :=
  [("NoMemory", 0), ("UnsupportedType", 1), ("NonStringKey", 2),
   ("NonStringKeyType", 3), ("IntKeyRange", 4), ("StrictInteger", 5),
   ("CircularReference", 6), ("DepthExceeded", 7), ("NonFiniteFloat", 8),
   ("UnbalancedContainer", 9), ("DefaultRecursionLimit", 10),
   ("TimeTzinfoSet", 11)]

/-- The source `error{Name, …}` part for `EncodeError`. -/
def encodeErrorParts : List Zjson.JsonSurface.Syntax.ErrorSetPart :=
  [.inline esSurfSpan encodeErrorNames.toArray]

/-- The source `Fail` and `ScanError` declaration parts. -/
def failDomParts : List Zjson.JsonSurface.Syntax.ErrorSetPart :=
  [.inline esSurfSpan #["PyError", "NoMemory", "BadTape"]]

def scanErrorParts : List Zjson.JsonSurface.Syntax.ErrorSetPart :=
  [.alias esSurfSpan "Fail", .inline esSurfSpan #["Refused"]]

/-- The `Fail` declaration resolves to its three constructors at codes 0..2. -/
theorem failDom_resolve :
    resolveErrorSetDecl emptyESctx failDomParts = .ok failDomMembers := by
  rfl

/-- A context with `Fail` visible as an alias, as `zigolean_fused_ext.zig`
imports it from `dom`. -/
private def scanErrorCtx : EncCtx :=
  { emptyESctx with errorSets := [("Fail", failDomMembers)] }

/-- `ScanError = Fail || error{Refused}` resolves to the four model error
names: the `Fail` constructors at codes 0..2 and `Refused` at code 3. -/
theorem scanError_resolve :
    resolveErrorSetDecl scanErrorCtx scanErrorParts = .ok errorNameTable := by
  rfl

/-- The resolved `ScanError` member codes are the model's error-union code set,
and `Refused` is code 3. -/
theorem scanError_denotation :
    (errorNameTable.map (fun p => p.2)) = scanErrorCodes ∧
    errorNameTable.find? (fun p => p.1 = "Refused") = some ("Refused", 3) ∧
    scanErrorTy.wf = true := by
  decide

/-- The `EncodeError` declaration resolves to its twelve constructors in
declaration order at codes 0..11. -/
theorem encodeError_resolve :
    resolveErrorSetDecl emptyESctx encodeErrorParts = .ok encodeErrorMembers := by
  rfl

/-- The resolved `EncodeError` constructor codes are exactly `0..11`, with
`NoMemory` first and `TimeTzinfoSet` last, and the error-union type is
well-formed. -/
theorem encodeError_denotation :
    (encodeErrorMembers.map (fun p => p.2)) = List.range 12 ∧
    encodeErrorMembers.find? (fun p => p.1 = "NoMemory") = some ("NoMemory", 0) ∧
    encodeErrorMembers.find? (fun p => p.1 = "TimeTzinfoSet") =
      some ("TimeTzinfoSet", 11) ∧
    (Ty.errorUnion (encodeErrorMembers.map (fun p => p.2)) .unit).wf = true := by
  decide

/-- Concrete witness for the shipped fused `ScanError`: the union has exactly
the four shipped names and `Refused` carries code 3. -/
theorem witness_scanError_members :
    errorNameTable.length = 4 ∧
    errorNameTable.find? (fun p => p.1 = "Refused") = some ("Refused", 3) := by
  decide

/-- Concrete witness for the shipped dumps `EncodeError`: all twelve
declaration-order constructors are present with `NoMemory` first and
`TimeTzinfoSet` last. -/
theorem witness_encodeError_members :
    encodeErrorMembers.length = 12 ∧
    encodeErrorMembers.find? (fun p => p.1 = "NoMemory") = some ("NoMemory", 0) ∧
    encodeErrorMembers.find? (fun p => p.1 = "TimeTzinfoSet") =
      some ("TimeTzinfoSet", 11) := by
  decide

/-- Non-vacuity witness: an error-set union declaration with a duplicate
alias constructor keeps the first code, while a fresh inline constructor is
assigned the next code. -/
theorem witness_errorSet_union_order :
    extendErrorNames [("Existing", 4)] ["Existing", "Fresh"] =
      [("Existing", 4), ("Fresh", 5)] := by
  decide

end Zjson.Theory.ZigSubset.SourceClosure
