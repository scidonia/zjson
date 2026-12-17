/-
Source semantics for the fused parser entry and container methods:

* `Parser.run` (`python/src/zigolean_fused_ext.zig:233-240`),
* `Parser.parseValueHere` (`:244-269`),
* `Parser.parseArray` (`:271-336`),
* `Parser.parseObject` (`:338-441`).

The control flow mirrors the pinned source: `try` propagates `ScanError`
(including the `Fail -> ScanError` coercion at `beginArray`/`beginObject`/
`pushBuilt`/`pushCached`/`endArray`/`endObject`), refusal writes thread
`Parser.refusal`, `skipWs` threads the cursor, and sink/DOM effects come from
the concrete denotations in `ParserPrereqDefs`/`ParserSinkContracts`.  The
helper bodies (`parseString`, `parseNumber`, `parseLiteral`,
`parseLiteralRun`), the nondeterministic `dom.newEmpty*` calls and the
`Fused.end` outcomes are the `ParserOps` oracle parameters.

The loops carry an explicit fuel, equal at the public wrappers to a linear
bound in the remaining document bytes (`2*(n-i+1)` for the container entry
methods and `2*(n-i+1)+1` for `parseValueHere`).  A contract theorem proves
that for a `ParserOpsWellBehaved` oracle no outcome is `outOfFuel`, so the
public source methods have exactly the source `ok`/`error` outcomes.
-/
import Zjson.ParserProof.FusedRefinement.ParserSinkContracts

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure

/-! ## Loop-step results for the container tails -/

/-- The tail of one array/object loop iteration is either a terminal
`ScanOutcome` or a state to continue the loop from. -/
inductive LoopStep where
  | finish (out : ScanOutcome ParserState)
  | cont (state : ParserState)

/-- `self.i += 1; self.skipWs();` at the start of `parseArray`/`parseObject`. -/
def openState (s : ParserState) : ParserState :=
  parserSkipWs { s with i := s.i + 1 }

/-- `self.snk.pushBuilt(dom.newEmpty*.())`: evaluate the DOM constructor over
the current receiver invocation and pass its `Fail!*PyObject` value to
`Fused.pushBuilt`. -/
def pushBuiltDom (ops : ParserOps) (A : AllocOp) (E : Env)
    (isDict : Bool) (s : ParserState) : ParserState × Except Fail Unit :=
  let r := match isDict with
    | true => ops.newEmptyDict s
    | false => ops.newEmptyList s
  sinkPushBuiltCall A E r.1 r.2

/-! ## Array tail -/

def arraySlowTail (ops : ParserOps) (s : ParserState) : LoopStep :=
  let s_ws := parserSkipWs s
  let i := s_ws.i
  if i < s_ws.n ∧ s_ws.doc[i]? = some 0x5D then
    let s2 := { s_ws with i := i + 1 }
    .finish (applyEndResult s2 (ops.endArray s2))
  else if i < s_ws.n ∧ s_ws.doc[i]? = some 0x2C then
    .cont (parserSkipWs { s_ws with i := i + 1 })
  else
    .finish (returnErrorOutcome
      (parserFailSource s_ws sinkReasonExpectedComma i))

def arrayTailChoice (ops : ParserOps) (s : ParserState) : LoopStep :=
  let vi := s.i
  if vi < s.n ∧ s.doc[vi]? = some 0x5D then
    let s2 := { s with i := vi + 1 }
    .finish (applyEndResult s2 (ops.endArray s2))
  else if vi < s.n ∧ s.doc[vi]? = some 0x2C then
    .cont (parserSkipWs { s with i := vi + 1 })
  else
    arraySlowTail ops s

/-! ## Object key, colon and value phases -/

def parseObjectKey (ops : ParserOps) (A : AllocOp) (s : ParserState) :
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
              let pushed := sinkPushCachedCall A s_lookup key
              match pushed.2 with
              | .ok () =>
                  let s1 := pushed.1
                  let s_rem :=
                    if parserCacheUsable s1 then
                      parserRememberKey A s1 [kc] 1 key
                    else s1
                  .ok { s_rem with i := key_q + 3 }
              | .error e =>
                  .error pushed.1 (ScanError.ofFail e)
          | none => ops.parseString s_lookup true
        else ops.parseString s true
    | none => ops.parseString s true
  else ops.parseString s true

def parseObjectColon (s : ParserState) : ScanOutcome ParserState :=
  let ki := s.i
  if ki < s.n ∧ s.doc[ki]? = some 0x3A then
    .ok { s with i := ki + 1 }
  else
    let s_ws := parserSkipWs s
    let i := s_ws.i
    if i < s_ws.n ∧ s_ws.doc[i]? = some 0x3A then
      .ok { s_ws with i := i + 1 }
    else
      returnErrorOutcome (parserFailSource s_ws sinkReasonExpectedColon i)

def objectSlowTail (ops : ParserOps) (s : ParserState) : LoopStep :=
  let s_ws := parserSkipWs s
  let i := s_ws.i
  if i < s_ws.n ∧ s_ws.doc[i]? = some 0x7D then
    let s2 := { s_ws with i := i + 1 }
    .finish (applyEndResult s2 (ops.endObject s2))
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

def objectTailChoice (ops : ParserOps) (s : ParserState) : LoopStep :=
  let vi := s.i
  if vi < s.n ∧ s.doc[vi]? = some 0x7D then
    let s2 := { s with i := vi + 1 }
    .finish (applyEndResult s2 (ops.endObject s2))
  else if vi < s.n ∧ s.doc[vi]? = some 0x2C then
    let s2 := parserSkipWs { s with i := vi + 1 }
    if s2.i < s2.n ∧ s2.doc[s2.i]? = some 0x22 then
      .cont s2
    else
      .finish (returnErrorOutcome
        (parserFailSource s2 sinkReasonUnexpectedByte s2.i))
  else
    objectSlowTail ops s

/-! ## Mutual source semantics -/

mutual

/-- Bounded source `Parser.parseValueHere`.  A cursor at or beyond `n`
refuses with `unexpected_byte`; container nesting checks `depth >= max_depth`;
the empty-container arms push the corresponding DOM constructor result through
`Fused.pushBuilt`; the scalar arms delegate to the helper oracle. -/
def parseValueHereAux (ops : ParserOps) (A : AllocOp) (E : Env) :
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
                  (pushBuiltDom ops A E true { s with i := i + 2 })
              else
                parseObjectAux ops A E f depth s
            else if b = 0x5B then
              if depth >= sinkMaxDepth then
                returnErrorOutcome (parserFailDepthSource s i)
              else if i + 1 < s.n ∧ s.doc[i + 1]? = some 0x5D then
                failCallOutcome
                  (pushBuiltDom ops A E false { s with i := i + 2 })
              else
                parseArrayAux ops A E f depth s
            else if b = 0x22 then ops.parseString s false
            else if b = 0x2D then ops.parseNumber s
            else if 0x30 ≤ b ∧ b ≤ 0x39 then ops.parseNumber s
            else if b = 0x74 ∨ b = 0x66 ∨ b = 0x6E then ops.parseLiteral s
            else
              returnErrorOutcome
                (parserFailSource s sinkReasonUnexpectedByte i)
        | none =>
            returnErrorOutcome
              (parserFailSource s sinkReasonUnexpectedByte i)

/-- Bounded source `Parser.parseArray` entry: `self.i += 1; self.skipWs();`,
the empty-array `pushBuilt(dom.newEmptyList())` return, the `beginArray` `try`,
and the loop. -/
def parseArrayAux (ops : ParserOps) (A : AllocOp) (E : Env) :
    Nat → Nat → ParserState → ScanOutcome ParserState
  | 0, _, s => .outOfFuel s
  | f + 1, depth, s =>
      let s1 := openState s
      if s1.i < s1.n ∧ s1.doc[s1.i]? = some 0x5D then
        failCallOutcome
          (pushBuiltDom ops A E false { s1 with i := s1.i + 1 })
      else
        tryFailCall (sinkBeginCall false)
          (fun s2 => parseArrayLoop ops A E f depth s2) s1

/-- Bounded source array loop.  Each iteration dispatches on the value lead
byte, applies `try` to the helper/container/pushBuilt call, then takes the
comma/`]` tail and recurses on the continuation cursor. -/
def parseArrayLoop (ops : ParserOps) (A : AllocOp) (E : Env) :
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
                ops.parseLiteralRun s
              else if lead = 0x2D then ops.parseNumber s
              else if 0x30 ≤ lead ∧ lead ≤ 0x39 then ops.parseNumber s
              else if lead = 0x22 then ops.parseString s false
              else if lead = 0x7B then
                if depth + 1 >= sinkMaxDepth then
                  returnErrorOutcome (parserFailDepthSource s li)
                else if li + 1 < s.n ∧
                    s.doc[li + 1]? = some 0x7D then
                  failCallOutcome
                    (pushBuiltDom ops A E true { s with i := li + 2 })
                else
                  parseObjectAux ops A E f (depth + 1) s
              else if lead = 0x5B then
                if depth + 1 >= sinkMaxDepth then
                  returnErrorOutcome (parserFailDepthSource s li)
                else if li + 1 < s.n ∧
                    s.doc[li + 1]? = some 0x5D then
                  failCallOutcome
                    (pushBuiltDom ops A E false { s with i := li + 2 })
                else
                  parseArrayAux ops A E f (depth + 1) s
              else
                returnErrorOutcome
                  (parserFailSource s sinkReasonUnexpectedByte li)
            match afterValue with
            | .ok s1 =>
                match arrayTailChoice ops s1 with
                | .cont s2 =>
                    parseArrayLoop ops A E f depth s2
                | .finish out => out
            | .error s1 e => .error s1 e
            | .outOfFuel s1 => .outOfFuel s1

/-- Bounded source `Parser.parseObject` entry: `self.i += 1; self.skipWs();`,
the empty-object `pushBuilt(dom.newEmptyDict())` return, the `beginObject`
`try`, and the loop. -/
def parseObjectAux (ops : ParserOps) (A : AllocOp) (E : Env) :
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
          (pushBuiltDom ops A E true { s1 with i := i + 1 })
      else if s1.doc[i]? = some 0x22 then
        tryFailCall (sinkBeginCall true)
          (fun s2 => parseObjectLoop ops A E f depth s2) s1
      else
        returnErrorOutcome
          (parserFailSource s1 sinkReasonUnexpectedByte i)

/-- Bounded source object loop: key parsing (including the optional-pointer
key-cache fast path), colon check, value dispatch and comma/`}` tail. -/
def parseObjectLoop (ops : ParserOps) (A : AllocOp) (E : Env) :
    Nat → Nat → ParserState → ScanOutcome ParserState
  | 0, _, s => .outOfFuel s
  | f + 1, depth, s =>
      match parseObjectKey ops A s with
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
                      if lead = 0x22 then ops.parseString s_ws false
                      else if lead = 0x2D then ops.parseNumber s_ws
                      else if 0x30 ≤ lead ∧ lead ≤ 0x39 then
                        ops.parseNumber s_ws
                      else if lead = 0x74 ∨ lead = 0x66 ∨ lead = 0x6E then
                        ops.parseLiteral s_ws
                      else if lead = 0x7B then
                        if depth + 1 >= sinkMaxDepth then
                          returnErrorOutcome
                            (parserFailDepthSource s_ws li)
                        else if li + 1 < s_ws.n ∧
                            s_ws.doc[li + 1]? = some 0x7D then
                          failCallOutcome
                            (pushBuiltDom ops A E true
                              { s_ws with i := li + 2 })
                        else
                          parseObjectAux ops A E f (depth + 1) s_ws
                      else if lead = 0x5B then
                        if depth + 1 >= sinkMaxDepth then
                          returnErrorOutcome
                            (parserFailDepthSource s_ws li)
                        else if li + 1 < s_ws.n ∧
                            s_ws.doc[li + 1]? = some 0x5D then
                          failCallOutcome
                            (pushBuiltDom ops A E false
                              { s_ws with i := li + 2 })
                        else
                          parseArrayAux ops A E f (depth + 1) s_ws
                      else
                        returnErrorOutcome
                          (parserFailSource s_ws sinkReasonUnexpectedByte
                            li)
                    match afterValue with
                    | .ok s1 =>
                        match objectTailChoice ops s1 with
                        | .cont s2 =>
                            parseObjectLoop ops A E f depth s2
                        | .finish out => out
                    | .error s1 e => .error s1 e
                    | .outOfFuel s1 => .outOfFuel s1

end

/-! ## Public source entry points -/

/-- `Parser.parseValueHere` with the source fuel bound `2*(n-i+1)+1`. -/
def parseValueHereSource (ops : ParserOps) (A : AllocOp) (E : Env)
    (depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  parseValueHereAux ops A E (2 * (s.n - s.i + 1) + 1) depth s

/-- `Parser.parseArray` with the source fuel bound `2*(n-i+1)`. -/
def parseArraySource (ops : ParserOps) (A : AllocOp) (E : Env)
    (depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  parseArrayAux ops A E (2 * (s.n - s.i + 1)) depth s

/-- `Parser.parseObject` with the source fuel bound `2*(n-i+1)`. -/
def parseObjectSource (ops : ParserOps) (A : AllocOp) (E : Env)
    (depth : Nat) (s : ParserState) : ScanOutcome ParserState :=
  parseObjectAux ops A E (2 * (s.n - s.i + 1)) depth s

/-- Source `Parser.run`: set `cache_on`, initialize the global key cache,
skip leading whitespace, parse one value at depth 0, skip trailing whitespace
and fail with `trailing_data` if bytes remain. -/
def parserRunSource (ops : ParserOps) (A : AllocOp) (E : Env)
    (s : ParserState) : ScanOutcome ParserState :=
  let s1 := { s with cacheOn := parserCacheUsable s }
  let s2 := { s1 with keyCache := keyCacheBegin s1.keyCache s1.n }
  let s3 := parserSkipWs s2
  match parseValueHereSource ops A E 0 s3 with
  | .error s4 e => .error s4 e
  | .outOfFuel s4 => .outOfFuel s4
  | .ok s4 =>
      let s5 := parserSkipWs s4
      if s5.i < s5.n then
        returnErrorOutcome
          (parserFailSource s5 sinkReasonTrailingData s5.i)
      else .ok s5
