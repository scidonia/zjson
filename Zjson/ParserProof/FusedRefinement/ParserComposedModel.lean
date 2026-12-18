/-
Composed parser model over `ParserInvOps`.

The control flow mirrors `ParserMethodsModel` (`parseValueHereAux`,
`parseArrayAux`, `parseArrayLoop`, `parseObjectAux`, `parseObjectLoop`,
`parseObjectKey`, and `parserRunSource`), except that every helper, DOM and
container-end operation is taken from the `ParserInvOps` structure (`H.ops`,
`H.A`, `H.E`), and the key-cache fast path remembers a parsed key through
`H.rememberKey` instead of `parserRememberKey`.

That substitution closes the old `parserRememberKey` `cachePtr` gap: the
canonical realization of `H.rememberKey` is `parserRememberKeyInv`, which
keeps the receiver's local key-cache pointer in step with the lazily
allocated key-cache cell.
-/
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserMethodsModel

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Composed array tail -/

def arraySlowTailInv {S : Singletons} (H : ParserInvOps S)
    (s : ParserState) : LoopStep :=
  let s_ws := parserSkipWs s
  let i := s_ws.i
  if i < s_ws.n ∧ s_ws.doc[i]? = some 0x5D then
    let s2 := { s_ws with i := i + 1 }
    .finish (applyEndResult s2 (H.ops.endArray s2))
  else if i < s_ws.n ∧ s_ws.doc[i]? = some 0x2C then
    .cont (parserSkipWs { s_ws with i := i + 1 })
  else
    .finish (returnErrorOutcome
      (parserFailSource s_ws sinkReasonExpectedComma i))

def arrayTailChoiceInv {S : Singletons} (H : ParserInvOps S)
    (s : ParserState) : LoopStep :=
  let vi := s.i
  if vi < s.n ∧ s.doc[vi]? = some 0x5D then
    let s2 := { s with i := vi + 1 }
    .finish (applyEndResult s2 (H.ops.endArray s2))
  else if vi < s.n ∧ s.doc[vi]? = some 0x2C then
    .cont (parserSkipWs { s with i := vi + 1 })
  else
    arraySlowTailInv H s

/-! ## Composed object key, colon and value phases -/

/-- Composed `Parser.parseObject` key phase.  The cacheable short-string fast
path parses the key through `keyCacheLookup`, `sinkPushCachedCall` and
`parserCacheUsable`, then calls `H.rememberKey s1 [kc] 1 key` in place of the
old `parserRememberKey`; every miss falls back to `H.ops.parseString`. -/
def parseObjectKeyInv {S : Singletons} (H : ParserInvOps S) (s : ParserState) :
    ScanOutcome ParserState :=
  let key_q := s.i
  if s.keyCache.enabled ∧ key_q + 2 < s.n ∧
      s.doc[key_q]? = some 0x22 ∧ s.doc[key_q + 2]? = some 0x22 then
    match s.doc[key_q + 1]? with
    | some kc =>
        if 0x20 ≤ kc.toNat ∧ kc.toNat < 0x80 ∧ kc ≠ 0x22 ∧ kc ≠ 0x5C then
          let lookup := keyCacheLookup s.keyCache [kc] 1
          let s_lookup := { s with keyCache := lookup.2 }
          match lookup.1 with
          | some key =>
              let pushed := sinkPushCachedCall H.A s_lookup key
              match pushed.2 with
              | .ok () =>
                  let s1 := pushed.1
                  let s_rem :=
                    if parserCacheUsable s1 then
                      H.rememberKey s1 [kc] 1 key
                    else s1
                  .ok { s_rem with i := key_q + 3 }
              | .error e =>
                  .error pushed.1 (ScanError.ofFail e)
          | none => H.ops.parseString s_lookup true
        else H.ops.parseString s true
    | none => H.ops.parseString s true
  else H.ops.parseString s true

def objectSlowTailInv {S : Singletons} (H : ParserInvOps S)
    (s : ParserState) : LoopStep :=
  let s_ws := parserSkipWs s
  let i := s_ws.i
  if i < s_ws.n ∧ s_ws.doc[i]? = some 0x7D then
    let s2 := { s_ws with i := i + 1 }
    .finish (applyEndResult s2 (H.ops.endObject s2))
  else if i < s_ws.n ∧ s_ws.doc[i]? = some 0x2C then
    let s2 := parserSkipWs { s_ws with i := i + 1 }
    if s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22 then
      .cont s2
    else
      .finish (returnErrorOutcome
        (parserFailSource s2 sinkReasonUnexpectedByte s2.i))
  else
    .finish (returnErrorOutcome
      (parserFailSource s_ws sinkReasonExpectedComma i))

def objectTailChoiceInv {S : Singletons} (H : ParserInvOps S)
    (s : ParserState) : LoopStep :=
  let vi := s.i
  if vi < s.n ∧ s.doc[vi]? = some 0x7D then
    let s2 := { s with i := vi + 1 }
    .finish (applyEndResult s2 (H.ops.endObject s2))
  else if vi < s.n ∧ s.doc[vi]? = some 0x2C then
    let s2 := parserSkipWs { s with i := vi + 1 }
    if s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22 then
      .cont s2
    else
      .finish (returnErrorOutcome
        (parserFailSource s2 sinkReasonUnexpectedByte s2.i))
  else
    objectSlowTailInv H s

/-! ## Mutual composed semantics -/

mutual

/-- Composed bounded `Parser.parseValueHere`. -/
def parseValueHereAuxInv {S : Singletons} (H : ParserInvOps S) :
    Nat → Nat → ParserState → ScanOutcome ParserState
  | 0, _, s => .outOfFuel s
  | f + 1, depth, s =>
      let i := s.i
      if i >= s.n then
        returnErrorOutcome (parserFailSource s sinkReasonUnexpectedByte i)
      else
        match s.doc[i]? with
        | some b =>
            if b = 0x7B then
              if depth >= sinkMaxDepth then
                returnErrorOutcome (parserFailDepthSource s i)
              else if i + 1 < s.n ∧ s.doc[i + 1]? = some 0x7D then
                failCallOutcome
                  (pushBuiltDom H.ops H.A H.E true { s with i := i + 2 })
              else
                parseObjectAuxInv H f depth s
            else if b = 0x5B then
              if depth >= sinkMaxDepth then
                returnErrorOutcome (parserFailDepthSource s i)
              else if i + 1 < s.n ∧ s.doc[i + 1]? = some 0x5D then
                failCallOutcome
                  (pushBuiltDom H.ops H.A H.E false { s with i := i + 2 })
              else
                parseArrayAuxInv H f depth s
            else if b = 0x22 then H.ops.parseString s false
            else if b = 0x2D then H.ops.parseNumber s
            else if 0x30 ≤ b ∧ b ≤ 0x39 then H.ops.parseNumber s
            else if b = 0x74 ∨ b = 0x66 ∨ b = 0x6E then
              H.ops.parseLiteral s
            else
              returnErrorOutcome
                (parserFailSource s sinkReasonUnexpectedByte i)
        | none =>
            returnErrorOutcome
              (parserFailSource s sinkReasonUnexpectedByte i)

/-- Composed bounded `Parser.parseArray` entry. -/
def parseArrayAuxInv {S : Singletons} (H : ParserInvOps S) :
    Nat → Nat → ParserState → ScanOutcome ParserState
  | 0, _, s => .outOfFuel s
  | f + 1, depth, s =>
      let s1 := openState s
      if s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D then
        failCallOutcome
          (pushBuiltDom H.ops H.A H.E false { s1 with i := s1.i + 1 })
      else
        tryFailCall (sinkBeginCall false)
          (fun s2 => parseArrayLoopInv H f depth s2) s1

/-- Composed bounded source array loop. -/
def parseArrayLoopInv {S : Singletons} (H : ParserInvOps S) :
    Nat → Nat → ParserState → ScanOutcome ParserState
  | 0, _, s => .outOfFuel s
  | f + 1, depth, s =>
      let li := s.i
      if li >= s.n then
        returnErrorOutcome (parserFailSource s sinkReasonUnexpectedByte li)
      else
        match s.doc[li]? with
        | none =>
            returnErrorOutcome
              (parserFailSource s sinkReasonUnexpectedByte li)
        | some lead =>
            let afterValue : ScanOutcome ParserState :=
              if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
                H.ops.parseLiteralRun s
              else if lead = 0x2D then H.ops.parseNumber s
              else if 0x30 ≤ lead ∧ lead ≤ 0x39 then H.ops.parseNumber s
              else if lead = 0x22 then H.ops.parseString s false
              else if lead = 0x7B then
                if depth + 1 >= sinkMaxDepth then
                  returnErrorOutcome (parserFailDepthSource s li)
                else if li + 1 < s.n ∧
                    s.doc[li + 1]? = some 0x7D then
                  failCallOutcome
                    (pushBuiltDom H.ops H.A H.E true { s with i := li + 2 })
                else
                  parseObjectAuxInv H f (depth + 1) s
              else if lead = 0x5B then
                if depth + 1 >= sinkMaxDepth then
                  returnErrorOutcome (parserFailDepthSource s li)
                else if li + 1 < s.n ∧
                    s.doc[li + 1]? = some 0x5D then
                  failCallOutcome
                    (pushBuiltDom H.ops H.A H.E false { s with i := li + 2 })
                else
                  parseArrayAuxInv H f (depth + 1) s
              else
                returnErrorOutcome
                  (parserFailSource s sinkReasonUnexpectedByte li)
            match afterValue with
            | .ok s1 =>
                match arrayTailChoiceInv H s1 with
                | .cont s2 =>
                    parseArrayLoopInv H f depth s2
                | .finish out => out
            | .error s1 e => .error s1 e
            | .outOfFuel s1 => .outOfFuel s1

/-- Composed bounded `Parser.parseObject` entry. -/
def parseObjectAuxInv {S : Singletons} (H : ParserInvOps S) :
    Nat → Nat → ParserState → ScanOutcome ParserState
  | 0, _, s => .outOfFuel s
  | f + 1, depth, s =>
      let s1 := openState s
      let i := s1.i
      if i >= s1.n then
        returnErrorOutcome
          (parserFailSource s1 sinkReasonUnexpectedByte i)
      else if s1.doc[i]? = some 0x7D then
        failCallOutcome
          (pushBuiltDom H.ops H.A H.E true { s1 with i := i + 1 })
      else if s1.doc[i]? = some 0x22 then
        tryFailCall (sinkBeginCall true)
          (fun s2 => parseObjectLoopInv H f depth s2) s1
      else
        returnErrorOutcome
          (parserFailSource s1 sinkReasonUnexpectedByte i)

/-- Composed bounded source object loop: key phase, colon check, value
dispatch and comma/`}` tail. -/
def parseObjectLoopInv {S : Singletons} (H : ParserInvOps S) :
    Nat → Nat → ParserState → ScanOutcome ParserState
  | 0, _, s => .outOfFuel s
  | f + 1, depth, s =>
      match parseObjectKeyInv H s with
      | .error s1 e => .error s1 e
      | .outOfFuel s1 => .outOfFuel s1
      | .ok s_key =>
          match parseObjectColon s_key with
          | .error s1 e => .error s1 e
          | .outOfFuel s1 => .outOfFuel s1
          | .ok s_colon =>
              let s_ws := parserSkipWs s_colon
              let li := s_ws.i
              if li >= s_ws.n then
                returnErrorOutcome
                  (parserFailSource s_ws sinkReasonUnexpectedByte li)
              else
                match s_ws.doc[li]? with
                | none =>
                    returnErrorOutcome
                      (parserFailSource s_ws sinkReasonUnexpectedByte li)
                | some lead =>
                    let afterValue : ScanOutcome ParserState :=
                      if lead = 0x22 then H.ops.parseString s_ws false
                      else if lead = 0x2D then H.ops.parseNumber s_ws
                      else if 0x30 ≤ lead ∧ lead ≤ 0x39 then
                        H.ops.parseNumber s_ws
                      else if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
                        H.ops.parseLiteral s_ws
                      else if lead = 0x7B then
                        if depth + 1 >= sinkMaxDepth then
                          returnErrorOutcome
                            (parserFailDepthSource s_ws li)
                        else if li + 1 < s_ws.n ∧
                            s_ws.doc[li + 1]? = some 0x7D then
                          failCallOutcome
                            (pushBuiltDom H.ops H.A H.E true
                              { s_ws with i := li + 2 })
                        else
                          parseObjectAuxInv H f (depth + 1) s_ws
                      else if lead = 0x5B then
                        if depth + 1 >= sinkMaxDepth then
                          returnErrorOutcome
                            (parserFailDepthSource s_ws li)
                        else if li + 1 < s_ws.n ∧
                            s_ws.doc[li + 1]? = some 0x5D then
                          failCallOutcome
                            (pushBuiltDom H.ops H.A H.E false
                              { s_ws with i := li + 2 })
                        else
                          parseArrayAuxInv H f (depth + 1) s_ws
                      else
                        returnErrorOutcome
                          (parserFailSource s_ws sinkReasonUnexpectedByte
                            li)
                    match afterValue with
                    | .ok s1 =>
                        match objectTailChoiceInv H s1 with
                        | .cont s2 =>
                            parseObjectLoopInv H f depth s2
                        | .finish out => out
                    | .error s1 e => .error s1 e
                    | .outOfFuel s1 => .outOfFuel s1

end

/-! ## Public composed entry points -/

/-- Composed `Parser.parseValueHere` with the source fuel bound
`2*(n-i+1)+1`. -/
def parseValueHereSourceInv {S : Singletons} (H : ParserInvOps S)
    (depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  parseValueHereAuxInv H (2 * (s.n - s.i + 1) + 1) depth s

/-- Composed `Parser.parseArray` with the source fuel bound `2*(n-i+1)`. -/
def parseArraySourceInv {S : Singletons} (H : ParserInvOps S)
    (depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  parseArrayAuxInv H (2 * (s.n - s.i + 1)) depth s

/-- Composed `Parser.parseObject` with the source fuel bound `2*(n-i+1)`. -/
def parseObjectSourceInv {S : Singletons} (H : ParserInvOps S)
    (depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  parseObjectAuxInv H (2 * (s.n - s.i + 1)) depth s

/-- Receiver initialization for the composed `Parser.run`: set `cache_on`,
initialize the global key cache over the receiver length, then skip leading
whitespace. -/
def parserRunInitInv (s : ParserState) : ParserState :=
  let s1 := { s with cacheOn := parserCacheUsable s }
  let s2 := { s1 with keyCache := keyCacheBegin s1.keyCache s1.n }
  parserSkipWs s2

/-- Composed source `Parser.run`: same control flow as `parserRunSource` over
the `ParserInvOps` oracle instance. -/
def parserRunSourceInv {S : Singletons} (H : ParserInvOps S)
    (s : ParserState) : ScanOutcome ParserState :=
  let s3 := parserRunInitInv s
  match parseValueHereSourceInv H 0 s3 with
  | .error s4 e => .error s4 e
  | .outOfFuel s4 => .outOfFuel s4
  | .ok s4 =>
      let s5 := parserSkipWs s4
      if s5.i < s5.n then
        returnErrorOutcome
          (parserFailSource s5 sinkReasonTrailingData s5.i)
      else .ok s5

end Zjson.ParserProof.FusedRefinement
