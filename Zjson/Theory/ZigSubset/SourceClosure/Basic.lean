/-
Public aggregator for the source-closure modules.
-/
import Zjson.Theory.ZigSubset.SourceClosure.Bitwise
import Zjson.Theory.ZigSubset.SourceClosure.OptionBits
import Zjson.Theory.ZigSubset.SourceClosure.Noncharacter
import Zjson.Theory.ZigSubset.SourceClosure.Walls
import Zjson.Theory.ZigSubset.SourceClosure.Encoded
import Zjson.Theory.ZigSubset.SourceClosure.ComptimeTables
import Zjson.Theory.ZigSubset.SourceClosure.SourceFormsClosures
import Zjson.Theory.ZigSubset.SourceClosure.DigitOps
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
import Zjson.Theory.ZigSubset.SourceClosure.ParserHeap
import Zjson.Theory.ZigSubset.SourceClosure.SkipWs
import Zjson.Theory.ZigSubset.SourceClosure.TailClose
import Zjson.Theory.ZigSubset.SourceClosure.FindClose
import Zjson.Theory.ZigSubset.SourceClosure.DecimalDigitCount
import Zjson.Theory.ZigSubset.SourceClosure.TinyParser
import Zjson.Theory.ZigSubset.SourceClosure.Features
import Zjson.Theory.ZigSubset.SourceClosure.FeatureForms
import Zjson.Theory.ZigSubset.SourceClosure.ExternDecls
import Zjson.Theory.ZigSubset.SourceClosure.ErrorSets
import Zjson.Theory.ZigSubset.SourceClosure.SinkEntryClosures
import Zjson.Theory.ZigSubset.SourceClosure.Checks
