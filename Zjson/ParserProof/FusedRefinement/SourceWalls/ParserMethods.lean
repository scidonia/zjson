/-
Parser entry and method source closures from `python/src/zigolean_fused_ext.zig`.

The six parser entry/method rows (`Parser.run`, `Parser.parseValueHere`,
`Parser.parseArray`, `Parser.parseObject`, `Parser.parseString`,
`Parser.parseNumber`) are closed and retired from the wall manifest:

* `Parser.parseString` is source-modeled, denoted, contracted and witnessed in
  `ParserStringSource.lean` (`parseStringSource_contract`,
  `parseStringSource_denotation`, `parseStringSource_witnesses`), built on the
  pinned helper slices in `ParserHelperSourcePins` and the DOM effects
  realization in `ParserStringEffectsRealization`.
* `Parser.parseNumber` is source-modeled, denoted, contracted and witnessed in
  `ParserNumberSource.lean` (`parseNumberSource_contract`,
  `parseNumberSource_denotation`, `parseNumberSource_witnesses`), with the
  effects realization in `ParserNumberEffectsRealization`.
* `Parser.run`, `Parser.parseValueHere`, `Parser.parseArray` and
  `Parser.parseObject` are closed by the composed source contracts and fused
  model agreement in `ParserEntrySource.lean` and
  `ParserEntryFusedAgreement.lean` (`parserRun_source_contract_full`,
  `parserRun_fusedModel_agreement`, `parserRunSource_witnesses`, and the
  C17/C18 helper modules `ParserC18RunTrace*`, `ParserContainerSimulation`,
  `ParserObjectKeyColonSimulation`).

The key-cache, literal, code-buffer, error-set, invariant and method-invariant
modules remain the supporting contracts imported below.
-/
import Zjson.ParserProof.FusedRefinement.SourceWalls.Types
import Zjson.Theory.ZigSubset.SourceClosure.ParserLiteralClosures
import Zjson.Theory.ZigSubset.SourceClosure.ParserCodeBufClosure
import Zjson.Theory.ZigSubset.SourceClosure.ParserMethodClosures
import Zjson.ParserProof.FusedRefinement.ParserHelperSourcePins
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.ParserProof.FusedRefinement.ParserKeyCacheInv
import Zjson.ParserProof.FusedRefinement.ParserDomInvContracts
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserComposedModel
import Zjson.ParserProof.FusedRefinement.ParserMethodInvContracts
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.ParserInvOpsWiring

set_option autoImplicit false

namespace Zjson.ParserProof.FusedRefinement

/-- No parser entry or method slice remains walled. -/
def parserSourceWallsParserMethods : List ParserSourceWall := []

theorem parserSourceWallsParserMethods_empty :
    parserSourceWallsParserMethods = [] := by rfl

/-- The parser method family contributes no residual feature rows. -/
def parserSourceWallZ0FeaturesParserMethods : List (String × List String) := []

theorem parserSourceWallZ0FeaturesParserMethods_empty :
    parserSourceWallZ0FeaturesParserMethods = [] := by rfl

end Zjson.ParserProof.FusedRefinement
