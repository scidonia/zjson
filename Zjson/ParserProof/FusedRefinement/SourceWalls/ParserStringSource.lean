/-
Source model, effect interface and denotation contract for `Parser.parseString`.

The interface `ParserStringEffects` abstracts the DOM string constructors, the
fused push operations and the key caches.  The source model mirrors the pinned
slices `Parser.fastCodes`, `Parser.fastEscaped`, `Parser.parseString`,
`Parser.parseStringHigh` and `Parser.parseEscapedStaged`
(`python/src/zigolean_fused_ext.zig:543-973`): the 32-byte block scan with a
special-byte mask, the scalar tail loop, the accept-only fast escape decoder,
the high-byte `scanUtf8Body`/policy/`newUnicodeKnown` path, the staged escape
decoder with `codeBuf`, digit-by-digit `\u` handling and surrogate pairs, the plain ASCII construction path, and the receiver/global key-cache branches.
-/
import Zjson.ParserProof.FusedRefinement.ParserHelperSourcePins
import Zjson.ParserProof.FusedRefinement.SourceWalls.ParserValueDenotation
import Zjson.ParserProof.FusedRefinement.ParserHelperAdapters
import Zjson.ParserProof.FusedRefinement.ParserInvariants
import Zjson.ParserProof.FusedRefinement.ParserKeyCacheInv
import Zjson.ParserProof.FusedRefinement.KeyCacheSource
import Zjson.ParserProof.FusedRefinement.ParserSourceCursorAdapters
import Zjson.Theory.ZigSubset.SourceClosure.FindClose
import Zjson.Theory.ZigSubset.SourceClosure.TailClose
import Zjson.Theory.ZigSubset.SourceClosure.PolicyCheck
import Zjson.Theory.ZigSubset.SourceClosure.ParserCodeBufClosure
import Zjson.MemoryBridge.UnicodeSourceContracts
import Zjson.MemoryBridge.BuilderSourceContracts
import Zjson.MemoryBridge.FusedDomContracts
import Zjson.ParserProof.ModelFused.Strings
import Zjson.ParserProof.ModelFused.StringLaws
import Zjson.ParserProof.ModelFused.FuelLaws
import Zjson.ParserProof.FusedRefinement.ParserInvWitnesses
import Zjson.ParserProof.FusedRefinement.ParserDocumentMem
import Zjson.ParserProof.FusedRefinement.ParserScratchPayload

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

namespace Zjson.ParserProof.FusedRefinement

open LeanLLVM.JSON
open Zjson.CPython
open Zjson.Core (AllocId)
open Zjson.MemoryBridge
open Zjson.Theory.ZigSubset.MemoryModel
open Zjson.Theory.ZigSubset.SourceClosure
open Zjson.ParserProof.ModelFused

/-! ## String effect interface -/

/-- The abstracted DOM constructor, fused push and key-cache leaves of
`Parser.parseString`. -/
structure ParserStringEffects (S : Singletons) where
  A : AllocOp
  E : Env
  newAscii : ParserState → List UInt8 → Except Fail (ParserState × ObjId)
  newUnicodeKnown : ParserState → List UInt8 → Nat → Nat →
    Except Fail (ParserState × ObjId)
  newUnicodeFromCodes : ParserState → List Nat → Nat → Nat →
    Except Fail (ParserState × ObjId)
  pushBuilt : ParserState → Except Fail ObjId → ParserState × Except Fail Unit
  pushCached : ParserState → ObjId → ParserState × Except Fail Unit
  rememberKey : ParserState → List UInt8 → Nat → ObjId → ParserState
  cacheLookup : ParserState → List UInt8 → Nat → Option ObjId × ParserState
  cacheStore : ParserState → List UInt8 → Nat → ObjId → ParserState

def parserMaxCodePoint (cs : List Nat) : Nat :=
  cs.foldl Nat.max 0

/-- Overlay one cell on a memory while keeping every other cell (and the
generation/id metadata consistent with the injected cell). -/
def parserMemOverlayCell (m : Mem) (id : AllocId) (c : Cell) : Mem :=
  { m with
      cells := fun j => if j = id then some c else m.cells j
      gens := fun j => if j = id then c.gen else m.gens j
      nextId := Nat.max m.nextId (id + 1)
      freeList := m.freeList.filter (fun j => j ≠ id) }

/-- Parser-framed M1 post-write image of a compact-string constructor: all
non-target parser cells (including the document cell) are preserved, the
result memory is well formed, and the fresh object cell carries the compact
storage layout and little-endian content of `st`.  This is the parser-state
image of the write transitions proved by `newAsciiStringWrite_safe`,
`newUnicodeKnownWrite_safe` and `newUnicodeFromCodesWrite_safe`. -/
def ParserStringWriteImage (L : PyUnicodeLayout) (s s' : ParserState)
    (o : ObjId) (st : PyStr) : Prop :=
  ∃ cell : Cell,
    s.mem.cells o = none ∧
    s'.mem = parserMemOverlayCell s.mem o cell ∧
    s'.mem.WF ∧
    (∀ id : AllocId, id ≠ o → s'.mem.cells id = s.mem.cells id) ∧
    s'.doc = s.doc ∧ s'.n = s.n ∧
    UnicodeStorageAt L s'.mem (unicodeAllocPtr o)
      (unicodeDataOffset L st.kind) (unicodeUnitSize st.kind)
      st.codePoints.length ∧
    UnicodeStorageContent L s'.mem o st

/-- The string constructors advance only the receiver invocation
`base.refs.inv`; every other receiver storage/frame field is preserved. -/
def ParserStringReceiverFrame (s s' : ParserState) : Prop :=
  s'.snk.stackPtr = s.snk.stackPtr ∧
  s'.snk.cachePtr = s.snk.cachePtr ∧
  s'.snk.cacheElemSize = s.snk.cacheElemSize ∧
  s'.snk.base.scratch = s.snk.base.scratch ∧
  s'.snk.base.onHeap = s.snk.base.onHeap ∧
  s'.snk.base.stackCap = s.snk.base.stackCap ∧
  s'.snk.base.cacheEnabled = s.snk.base.cacheEnabled ∧
  s'.snk.base.refs.root = s.snk.base.refs.root ∧
  s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
  s'.snk.base.refs.cache = s.snk.base.refs.cache ∧
  s'.snk.base.pending = s.snk.base.pending ∧
  s'.snk.base.keyCache = s.snk.base.keyCache

/-- Parser-level lifted `newAsciiString` effect: the CPython invocation
advances with a fresh ascii string of exactly the body bytes, the parser M1
memory preserves every non-result cell and the document cell, and the
document/cursor/refusal/saw-high/frame fields are unchanged. -/
def ParserNewAsciiStringOk (S : Singletons) (E : Env)
    (s s' : ParserState) (bytes : List UInt8) (o : ObjId) : Prop :=
  ∃ (r : ApiResult) (out : List Arg) (st : PyStr),
    UnicodeNewSuccess E s.snk.base.refs.inv s'.snk.base.refs.inv
      (bytes.length : Int) (0x7F : Int) r out o st ∧
    r = .newRef o ∧
    st.kind = .ascii ∧
    st.codePoints.length = bytes.length ∧
    st.codePoints = bytes.map (fun b => b.toNat) ∧
    (∀ b ∈ bytes, b.toNat ≤ 0x7F) ∧
    CellIs s'.snk.base.refs.inv o (.str st) ∧
    Invocation.MultiSafe S s'.snk.base.refs.inv ∧
    ParserStringWriteImage E.layout.unicode s s' o st ∧
    ParserInv S s' ∧
    s'.i = s.i ∧ s'.refusal = s.refusal ∧
    s'.sawHigh = s.sawHigh ∧ s'.keyCache = s.keyCache ∧
    s'.cacheOn = s.cacheOn ∧
    s'.snk.base.frames = s.snk.base.frames ∧
    ParserStringReceiverFrame s s'

/-- Parser-level lifted `newUnicodeKnown` effect: the body bytes decode to
`cs`, `nchars` and `maxchar` are the exact decoded length and maximum, the
fresh compact string stores `cs`, and the parser state/M1 frame is preserved. -/
def ParserNewUnicodeKnownOk (S : Singletons) (E : Env)
    (s s' : ParserState) (bytes : List UInt8) (nchars maxchar : Nat)
    (o : ObjId) : Prop :=
  ∃ (r : ApiResult) (out : List Arg) (st : PyStr) (cs : List Nat),
    UnicodeNewSuccess E s.snk.base.refs.inv s'.snk.base.refs.inv
      (nchars : Int) (unicodeWidthC maxchar : Int) r out o st ∧
    r = .newRef o ∧
    ModelFused.decodeBody (ByteString.literal bytes) 0 bytes.length = some cs ∧
    nchars = cs.length ∧
    maxchar = parserMaxCodePoint cs ∧
    maxchar ≤ 0x10FFFF ∧
    (∀ c ∈ cs, c ≤ unicodeWidthC maxchar) ∧
    st.kind = StrKind.ofMaxChar (unicodeWidthC maxchar) ∧
    st.codePoints = cs ∧
    st.codePoints.length = nchars ∧
    CellIs s'.snk.base.refs.inv o (.str st) ∧
    Invocation.MultiSafe S s'.snk.base.refs.inv ∧
    ParserStringWriteImage E.layout.unicode s s' o st ∧
    ParserInv S s' ∧
    s'.i = s.i ∧ s'.refusal = s.refusal ∧
    s'.sawHigh = s.sawHigh ∧ s'.keyCache = s.keyCache ∧
    s'.cacheOn = s.cacheOn ∧
    s'.snk.base.frames = s.snk.base.frames ∧
    ParserStringReceiverFrame s s'

/-- Parser-level lifted `newUnicodeFromCodes` effect: the `codes` list is the
masked `unicodeFromCodesValues` read through a `codesPtr` code buffer holding
exactly `codes`, the fresh compact string stores those code points, and the
parser state/M1 frame (including the document cell) is preserved. -/
def ParserNewUnicodeFromCodesOk (S : Singletons) (E : Env)
    (s s' : ParserState) (codes : List Nat) (nchars maxchar : Nat)
    (o : ObjId) : Prop :=
  ∃ (codesPtr : Ptr) (mCode : Mem) (r : ApiResult) (out : List Arg)
      (st : PyStr),
    UnicodeNewSuccess E s.snk.base.refs.inv s'.snk.base.refs.inv
      (nchars : Int) (unicodeCallMaxchar maxchar : Int) r out o st ∧
    r = .newRef o ∧
    codes.length = nchars ∧
    st.codePoints.length = nchars ∧
    codes = unicodeFromCodesValues mCode codesPtr nchars
      (unicodeWidthC maxchar) ∧
    st.codePoints = codes ∧
    st.kind = StrKind.ofMaxChar (unicodeCallMaxchar maxchar) ∧
    maxchar ≤ 0xFFFFFFFF ∧
    codesPtr.width = 4 ∧
    codesPtr.prov.id ≠ o ∧
    (∀ q, q < nchars → codesPtr.Readable mCode q) ∧
    mCode.WF ∧
    (∀ id : AllocId, id ≠ o → id ≠ codesPtr.prov.id →
      mCode.cells id = s.mem.cells id) ∧
    CellIs s'.snk.base.refs.inv o (.str st) ∧
    Invocation.MultiSafe S s'.snk.base.refs.inv ∧
    ParserStringWriteImage E.layout.unicode s s' o st ∧
    ParserInv S s' ∧
    s'.i = s.i ∧ s'.refusal = s.refusal ∧
    s'.sawHigh = s.sawHigh ∧ s'.keyCache = s.keyCache ∧
    s'.cacheOn = s.cacheOn ∧
    s'.snk.base.frames = s.snk.base.frames ∧
    ParserStringReceiverFrame s s'

/-- The source-effect specification of `ParserStringEffects`, stated against
the parser-framed lifted constructor relations, push and key-cache contracts. -/
structure ParserStringEffects.Spec (S : Singletons)
    (e : ParserStringEffects S) : Prop where
  alloc_admissible : e.A.Admissible
  env_layout : e.E.layout.sequence.Assumptions ∧
    e.E.layout.unicode.Assumptions
  newAscii_ok : ∀ {s s' o bytes}, ParserInv S s →
    e.newAscii s bytes = .ok (s', o) →
      ParserNewAsciiStringOk S e.E s s' bytes o
  newAscii_err : ∀ {s bytes f}, ParserInv S s →
    e.newAscii s bytes = .error f →
      f = .pyError
  newUnicodeKnown_ok : ∀ {s s' o bytes nchars maxchar}, ParserInv S s →
    e.newUnicodeKnown s bytes nchars maxchar = .ok (s', o) →
      ParserNewUnicodeKnownOk S e.E s s' bytes nchars maxchar o
  newUnicodeKnown_err : ∀ {s bytes nchars maxchar f}, ParserInv S s →
    e.newUnicodeKnown s bytes nchars maxchar = .error f →
      f = .pyError
  newUnicodeFromCodes_ok : ∀ {s s' o codes nchars maxchar}, ParserInv S s →
    e.newUnicodeFromCodes s codes nchars maxchar = .ok (s', o) →
      ParserNewUnicodeFromCodesOk S e.E s s' codes nchars maxchar o
  newUnicodeFromCodes_err : ∀ {s codes nchars maxchar f}, ParserInv S s →
    e.newUnicodeFromCodes s codes nchars maxchar = .error f →
      f = .pyError
  pushBuilt_spec : ∀ {s s' : ParserState} {built : Except Fail ObjId}
      {r : Except Fail Unit},
    ParserInv S s →
    (∀ o : ObjId, built = .ok o →
      o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids) →
    e.pushBuilt s built = (s', r) →
      ParserInv S s' ∧
      s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
      s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
      s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
      s'.snk.base.keyCache = s.snk.base.keyCache ∧
      (∀ o : ObjId, built = .ok o → r = .ok () →
        s'.snk.base.pending = s.snk.base.pending ∧
        s'.snk.base.frames = s.snk.base.frames ∧
        o ∉ s'.snk.base.refs.inv.errRefs ∧
        s'.snk.trackedOccurs o ≤ s'.snk.base.refs.inv.owned.occurs o ∧
        o ∉ s'.keyCache.ids ∧
        s'.snk.base.refs.inv = s.snk.base.refs.inv ∧
        ParserRootSlot s'.snk (some o) ∧
        (s'.snk.base.refs.stack =
          if s.snk.base.frames = [] then s.snk.base.refs.stack
          else s.snk.base.refs.stack ++ [some o]) ∧
        (s'.snk.base.refs.root =
          if s.snk.base.frames = [] then some o else s.snk.base.refs.root)) ∧
      (∀ f : Fail, built = .error f → r = .ok () →
        s'.snk.base.pending ≠ none ∧
        ParserRootSlot s'.snk none ∧
        s'.snk.base.frames = markLastFailed s.snk.base.frames ∧
        (s'.snk.base.refs.stack =
          if s.snk.base.frames = [] then s.snk.base.refs.stack
          else s.snk.base.refs.stack ++ [none]) ∧
        (s'.snk.base.refs.root =
          if s.snk.base.frames = [] then none else s.snk.base.refs.root)) ∧
      (∀ err : Fail, r = .error err →
        err = .noMemory ∧ s'.mem = s.mem ∧
        s'.snk.base.frames = s.snk.base.frames ∧
        s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
        s'.snk.base.refs.root = s.snk.base.refs.root) ∧
      (∀ o : ObjId, built = .ok o →
        ∀ (x : ObjId) (c : HeapObject), x ≠ o →
          s.snk.base.refs.inv.heap.lookup x = some c →
          ∃ c' : HeapObject,
            s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∧
      (∀ f : Fail, built = .error f →
        ∀ (x : ObjId) (c : HeapObject),
          s.snk.base.refs.inv.heap.lookup x = some c →
          ∃ c' : HeapObject,
            s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∧
      (∀ o : ObjId, built = .ok o →
        ∀ x : ObjId, x ≠ o →
          s'.snk.base.refs.inv.owned.occurs x =
            s.snk.base.refs.inv.owned.occurs x) ∧
      (∀ f : Fail, built = .error f →
        ∀ x : ObjId,
          s'.snk.base.refs.inv.owned.occurs x =
            s.snk.base.refs.inv.owned.occurs x)
  pushCached_spec : ∀ {s s' obj res}, ParserInv S s →
    s.snk.base.refs.inv.heap.live obj = true →
    e.pushCached s obj = (s', res) →
      ParserInv S s' ∧ s'.snk.base.frames = s.snk.base.frames ∧
      s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
      s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
      s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
      s'.snk.base.keyCache = s.snk.base.keyCache ∧
      (res = .ok () →
        s'.snk.base.pending = s.snk.base.pending ∧
        s'.snk.base.refs.inv.owned.occurs obj =
          s.snk.base.refs.inv.owned.occurs obj + 1 ∧
        (∀ x ≠ obj, s'.snk.base.refs.inv.owned.occurs x =
          s.snk.base.refs.inv.owned.occurs x) ∧
        (s'.snk.base.refs.stack =
          if s.snk.base.frames = [] then s.snk.base.refs.stack
          else s.snk.base.refs.stack ++ [some obj]) ∧
        (s'.snk.base.refs.root =
          if s.snk.base.frames = [] then some obj else s.snk.base.refs.root)) ∧
      (∀ f, res = .error f → f = .noMemory ∧ s' = s) ∧
      (∀ (x : ObjId) (c : HeapObject),
        s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj)
  rememberKey_spec : ∀ s bytes len obj, ParserInv S s →
    s.snk.base.refs.inv.heap.live obj = true →
    let out := e.rememberKey s bytes len obj
    ParserInv S out ∧ out.doc = s.doc ∧ out.n = s.n ∧ out.i = s.i ∧
      out.refusal = s.refusal ∧ out.sawHigh = s.sawHigh ∧
      out.cacheOn = s.cacheOn ∧ out.keyCache = s.keyCache ∧
      out.snk.base.refs.stack = s.snk.base.refs.stack ∧
      out.snk.base.refs.root = s.snk.base.refs.root ∧
      out.snk.base.frames = s.snk.base.frames ∧
      out.snk.base.pending = s.snk.base.pending ∧
      out.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs ∧
      (∀ (x : ObjId) (c : HeapObject),
        s.snk.base.refs.inv.heap.lookup x = some c →
        ∃ c' : HeapObject,
          out.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∧
      (∀ x : ObjId, x ≠ obj →
        out.snk.base.refs.inv.owned.occurs x =
          s.snk.base.refs.inv.owned.occurs x)
  cacheLookup_spec : ∀ {s bytes len}, ParserInv S s →
    len ≤ bytes.length →
    let out := e.cacheLookup s bytes len
    ParserInv S out.2 ∧
      out.2.doc = s.doc ∧ out.2.n = s.n ∧ out.2.i = s.i ∧
      out.2.refusal = s.refusal ∧ out.2.sawHigh = s.sawHigh ∧
      out.2.cacheOn = s.cacheOn ∧ out.2.snk = s.snk ∧ out.2.mem = s.mem ∧
      out.2.keyCache.single = s.keyCache.single ∧
      out.2.keyCache.table = s.keyCache.table ∧
      out.2.keyCache.ids = s.keyCache.ids ∧
      out.2.keyCache.tornDown = s.keyCache.tornDown ∧
      (s.keyCache.enabled = false → out.2.keyCache.enabled = false) ∧
      (∀ key : ObjId, out.1 = some key -> key ∈ s.keyCache.ids)
  cacheStore_spec : ∀ {s bytes len obj}, ParserInv S s →
    len ≤ bytes.length →
    s.snk.base.refs.inv.heap.live obj = true →
    obj ∉ s.snk.base.refs.inv.errRefs →
    let out := e.cacheStore s bytes len obj
    ParserInv S out ∧ out.doc = s.doc ∧ out.n = s.n ∧ out.i = s.i ∧
      out.refusal = s.refusal ∧ out.sawHigh = s.sawHigh ∧
      out.cacheOn = s.cacheOn ∧
      out.keyCache.enabled = s.keyCache.enabled ∧
      out.keyCache.misses = s.keyCache.misses ∧
      out.keyCache.tornDown = s.keyCache.tornDown ∧
      out.keyCache.single.length = keyCacheSingleLen ∧
      out.keyCache.table.length = keyCacheSlots ∧
      out.snk.base.refs.stack = s.snk.base.refs.stack ∧
      out.snk.base.refs.root = s.snk.base.refs.root ∧
      out.snk.base.frames = s.snk.base.frames ∧
      out.snk.base.pending = s.snk.base.pending ∧
      (∀ (x : ObjId) (c : HeapObject),
        s.snk.base.refs.inv.heap.lookup x = some c →
        (∃ c' : HeapObject,
           out.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∨
        (out.snk.base.refs.inv.heap.lookup x = none ∧
           s.snk.base.refs.inv.owned.occurs x = 1 ∧
           ∃ old : ObjId,
             keyCacheStoreOld s.keyCache bytes len = some old ∧ x = old))

/-! ## Byte and helper models -/

def parserDocByte (s : ParserState) (idx : Nat) : UInt8 :=
  (s.doc[idx]?).getD 0

def parserBodyBytes (s : ParserState) (bodyStart close : Nat) : List UInt8 :=
  ((s.doc.drop bodyStart).take (close - bodyStart)).toList

def parserFailOutcome (s : ParserState) (reason offset : Nat) :
    ScanOutcome ParserState :=
  let r := parserFailSource s reason offset
  .error r.1 r.2

def parserSpecialByte (b : UInt8) : Bool :=
  decide (b = 0x22 ∨ b = 0x5C ∨ b < 0x20)

def parserFirstSpecialAux : Nat → List UInt8 → Option Nat
  | _, [] => none
  | k, b :: rest =>
      if parserSpecialByte b then some k else parserFirstSpecialAux (k + 1) rest

def parserFirstSpecial? (bs : List UInt8) : Option Nat :=
  parserFirstSpecialAux 0 bs

def parserHex4At (s : ParserState) (idx : Nat) : Option Nat :=
  match s.doc[idx]?, s.doc[idx + 1]?, s.doc[idx + 2]?, s.doc[idx + 3]? with
  | some b0, some b1, some b2, some b3 =>
      match hexDigit b0, hexDigit b1, hexDigit b2, hexDigit b3 with
      | some d0, some d1, some d2, some d3 =>
          some (((d0 * 16 + d1) * 16 + d2) * 16 + d3)
      | _, _, _, _ => none
  | _, _, _, _ => none

/-- The outcome of `Parser.fastEscaped`: accept with the post-state, decline
without changing the receiver, or fail. -/
inductive FastEscapedResult where
  | accepted (s : ParserState)
  | declined (s : ParserState)
  | failed (s : ParserState) (e : ScanError)

/-- Fuel-indexed mirror of `Parser.fastEscaped` (lines 553-654): accept-only
decoder for a body with an escape, up to the 64-code-point scratch window. -/
def fastEscapedAux {S : Singletons} (effects : ParserStringEffects S)
    (q : Nat) :
    Nat → ParserState → Nat → Nat → Nat → List Nat → Bool →
      FastEscapedResult
  | 0, s, _, _, _, _, _ => .declined s
  | fuel + 1, s, i, o, maxchar, codes, rawHigh =>
      if i ≥ s.n then .declined s
      else
        let c := parserDocByte s i
        if c = 0x22 then
          match effects.newUnicodeFromCodes s codes o maxchar with
          | .error f =>
              match effects.pushBuilt s (.error f) with
              | (s2, .error f2) => .failed s2 (ScanError.ofFail f2)
              | (s2, .ok ()) =>
                  let s3 := { s2 with i := i + 1, sawHigh := s2.sawHigh || rawHigh }
                  .accepted s3
          | .ok (s1, obj) =>
              match effects.pushBuilt s1 (.ok obj) with
              | (s2, .error f) => .failed s2 (ScanError.ofFail f)
              | (s2, .ok ()) =>
                  let s3 := { s2 with i := i + 1, sawHigh := s2.sawHigh || rawHigh }
                  .accepted s3
        else if c < 0x20 then .declined s
        else if c ≠ 0x5C then
          if c < 0x80 then
            if o ≥ 64 then .declined s
            else
              fastEscapedAux effects q fuel s (i + 1) (o + 1) maxchar
                (codes ++ [c.toNat]) rawHigh
          else
            match utf8Step s.doc i s.n with
            | none => .declined s
            | some (cp, k) =>
                if IsNoncharacter cp then .declined s
                else if o ≥ 64 then .declined s
                else
                  fastEscapedAux effects q fuel s (i + k) (o + 1)
                    (Nat.max maxchar cp) (codes ++ [cp]) true
        else
          let i1 := i + 1
          if i1 ≥ s.n then .declined s
          else
            let e := parserDocByte s i1
            if e = 0x75 then
              if i1 + 4 ≥ s.n then .declined s
              else
                match parserHex4At s (i1 + 1) with
                | none => .declined s
                | some hi =>
                    let i2 := i1 + 5
                    let res : Option (Nat × Nat) :=
                      if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                        if 0xDC00 ≤ hi then none
                        else if i2 + 1 ≥ s.n then none
                        else if parserDocByte s i2 ≠ 0x5C ∨
                            parserDocByte s (i2 + 1) ≠ 0x75 then none
                        else if i2 + 5 ≥ s.n then none
                        else
                          match parserHex4At s (i2 + 2) with
                          | none => none
                          | some lo =>
                              if lo < 0xDC00 ∨ lo > 0xDFFF then none
                              else
                                some (0x10000 +
                                  ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                  i2 + 6)
                      else some (hi, i2)
                    match res with
                    | none => .declined s
                    | some (cp, next) =>
                        if IsNoncharacter cp then .declined s
                        else if o ≥ 64 then .declined s
                        else
                          fastEscapedAux effects q fuel s next (o + 1)
                            (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                            (codes ++ [cp]) rawHigh
            else
              let cp? : Option Nat :=
                if e = 0x22 then some 0x22
                else if e = 0x5C then some 0x5C
                else if e = 0x2F then some 0x2F
                else if e = 0x62 then some 0x08
                else if e = 0x66 then some 0x0C
                else if e = 0x6E then some 0x0A
                else if e = 0x72 then some 0x0D
                else if e = 0x74 then some 0x09
                else none
              match cp? with
              | none => .declined s
              | some cp =>
                  if o ≥ 64 then .declined s
                  else
                    fastEscapedAux effects q fuel s (i1 + 1) (o + 1)
                      (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                      (codes ++ [cp]) rawHigh

def fastEscapedSource {S : Singletons} (effects : ParserStringEffects S)
    (s : ParserState) (q : Nat) : FastEscapedResult :=
  fastEscapedAux effects q (s.n + 1) s (q + 1) 0 0 [] false

/-- The result of scanning to the closing quote of a string. -/
inductive ParserStringScan where
  | done (s : ParserState) (close : Nat) (special : Bool) (high : Bool)
  | accepted (s : ParserState)
  | error (s : ParserState) (e : ScanError)

/-- Scalar tail loop of `Parser.parseString` (fewer than 32 bytes remain or no
special byte was found in the block loop). -/
def parserTailScan {S : Singletons} (effects : ParserStringEffects S)
    (q : Nat) :
    Nat → ParserState → Nat → Bool → Bool → ParserStringScan
  | 0, s, _, _, _ =>
      .error (parserFailSource s sinkReasonUnexpectedEnd q).1 .refused
  | fuel + 1, s, j, special, high =>
      if j ≥ s.n then
        .error (parserFailSource s sinkReasonUnexpectedEnd q).1 .refused
      else
        let c := parserDocByte s j
        if c = 0x22 then .done s j special high
        else if c = 0x5C then
          match fastEscapedSource effects s q with
          | .accepted s' => .accepted s'
          | .failed s' e => .error s' e
          | .declined _ =>
              parserTailScan effects q fuel s (j + 2) true high
        else
          let special' := special || decide (c < 0x20)
          let high' := high || decide (0x80 ≤ c.toNat)
          parserTailScan effects q fuel s (j + 1) special' high'

/-- 32-byte block scan of `Parser.parseString`: load 32 bytes, OR their high
bits, find the first special byte with the mask, and break on a quote or a
backslash/control byte. -/
def parserBlockScan {S : Singletons} (effects : ParserStringEffects S)
    (q : Nat) :
    Nat → ParserState → Nat → Bool → Bool → ParserStringScan
  | 0, s, i, special, hvHigh =>
      parserTailScan effects q (s.n + 1) s i special hvHigh
  | fuel + 1, s, i, special, hvHigh =>
      if i + 32 ≤ s.n then
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        match parserFirstSpecial? block with
        | none =>
            parserBlockScan effects q fuel s (i + 32) special hvHigh'
        | some k =>
            let atIdx := i + k
            let b := parserDocByte s atIdx
            if b = 0x22 then .done s atIdx false hvHigh'
            else if b = 0x5C then
              match fastEscapedSource effects s q with
              | .accepted s' => .accepted s'
              | .failed s' e => .error s' e
              | .declined _ =>
                  match ModelFused.findClose s.doc q with
                  | some close => .done s close true hvHigh'
                  | none =>
                      .error (parserFailSource s sinkReasonUnexpectedEnd q).1
                        .refused
            else
              match ModelFused.findClose s.doc q with
              | some close => .done s close true hvHigh'
              | none =>
                  .error (parserFailSource s sinkReasonUnexpectedEnd q).1
                    .refused
      else
        parserTailScan effects q (s.n + 1) s i special hvHigh

def parserStringScanSource {S : Singletons}
    (effects : ParserStringEffects S) (s : ParserState) (q : Nat) :
    ParserStringScan :=
  parserBlockScan effects q (s.n + 1) s (q + 1) false false

/-! ## High-byte and staged escape paths -/

/-- Mirror of `Parser.parseStringHigh` (lines 771-798). -/
def parseStringHighSource {S : Singletons}
    (effects : ParserStringEffects S) (s : ParserState)
    (bodyStart close : Nat) (cacheKeys : Bool) : ScanOutcome ParserState :=
  let s1 := { s with sawHigh := true }
  match ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      let r := parserFailSource s1 sinkReasonBadUtf8 s.n
      .error r.1 r.2
  | some cs =>
      match ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          let r := parserFailSource s1 sinkReasonNoncharacter k
          .error r.1 r.2
      | none =>
          let len := close - bodyStart
          let body := parserBodyBytes s1 bodyStart close
          let nchars := cs.length
          let maxchar := parserMaxCodePoint cs
          match effects.newUnicodeKnown s1 body nchars maxchar with
          | .error f =>
              let pb := effects.pushBuilt s1 (.error f)
              match pb.2 with
              | .error f2 => .error pb.1 (ScanError.ofFail f2)
              | .ok () => .ok pb.1
          | .ok (s2, obj) =>
              let pb := effects.pushBuilt s2 (.ok obj)
              match pb.2 with
              | .error f2 => .error pb.1 (ScanError.ofFail f2)
              | .ok () =>
                  let s3 := pb.1
                  if cacheKeys then
                    if decide (len ≤ keyCacheMaxKey) && parserCacheUsable s3 then
                      .ok (effects.rememberKey s3 body len obj)
                    else .ok s3
                  else .ok s3

/-- `hex4At` in the staged decoder's digit-by-digit near-end order. -/
inductive ParserHexResult where
  | ok (cp : Nat)
  | bad (reason : Nat) (offset : Nat)

def parserHex4Digits (s : ParserState) (q : Nat) (base : Nat)
    (badReason : Nat) :
    Nat → Nat → Nat → Nat → ParserHexResult
  | 0, _, _, cp => .ok cp
  | rem + 1, offset, qpos, cp =>
      let p := base + offset
      if p ≥ s.n then .bad sinkReasonUnexpectedEnd q
      else
        match hexDigit (parserDocByte s p) with
        | some v =>
            parserHex4Digits s q base badReason rem (offset + 1) qpos
              (cp * 16 + v)
        | none => .bad badReason qpos

/-- The `\u` escape decoder of `Parser.parseEscapedStaged`: direct `hex4At`
when four digits are inside the document, else digit-by-digit with the exact
end-of-document order, then high-surrogate pairing and noncharacter check. -/
def parserStagedUnicodeEscape (s : ParserState) (q qpos i1 : Nat) :
    Except (Nat × Nat) (Nat × Nat) :=
  let hiResult :
      Except (Nat × Nat) Nat :=
    if i1 + 4 < s.n then
      match parserHex4At s (i1 + 1) with
      | some hx => .ok hx
      | none => .error (sinkReasonBadEscape, qpos)
    else
      match parserHex4Digits s q i1 sinkReasonBadEscape 4 1 qpos 0 with
      | .ok cp => .ok cp
      | .bad reason off => .error (reason, off)
  match hiResult with
  | .error err => .error err
  | .ok hi =>
      let i2 := i1 + 5
      if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
        if 0xDC00 ≤ hi then
          .error (sinkReasonUnpairedSurrogate, qpos)
        else if i2 ≥ s.n then
          .error (sinkReasonUnexpectedEnd, q)
        else if parserDocByte s i2 ≠ 0x5C then
          .error (sinkReasonUnpairedSurrogate, qpos)
        else if i2 + 1 ≥ s.n then
          .error (sinkReasonUnexpectedEnd, q)
        else if parserDocByte s (i2 + 1) ≠ 0x75 then
          .error (sinkReasonUnpairedSurrogate, qpos)
        else
          let loResult : Except (Nat × Nat) Nat :=
            if i2 + 5 < s.n then
              match parserHex4At s (i2 + 2) with
              | some hx => .ok hx
              | none => .error (sinkReasonUnpairedSurrogate, qpos)
            else
              match parserHex4Digits s q i2 sinkReasonUnpairedSurrogate
                  4 2 qpos 0 with
              | .ok lo => .ok lo
              | .bad reason off => .error (reason, off)
          match loResult with
          | .error err => .error err
          | .ok lo =>
              if lo < 0xDC00 ∨ lo > 0xDFFF then
                .error (sinkReasonUnpairedSurrogate, qpos)
              else
                .ok (0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                  i2 + 6)
      else
        .ok (hi, i2)

/-- The push/finish step of `parseEscapedStaged` and `fastEscaped`: construct
from the decoded code points and push the deferred construction result. -/
def stagedFinish {S : Singletons} (effects : ParserStringEffects S)
    (s : ParserState) (codes : List Nat) (o maxchar close : Nat) :
    ScanOutcome ParserState :=
  match effects.newUnicodeFromCodes s codes o maxchar with
  | .error f =>
      let pb := effects.pushBuilt s (.error f)
      match pb.2 with
      | .error f2 => .error pb.1 (ScanError.ofFail f2)
      | .ok () => .ok { pb.1 with i := close + 1 }
  | .ok (s1, obj) =>
      let pb := effects.pushBuilt s1 (.ok obj)
      match pb.2 with
      | .error f2 => .error pb.1 (ScanError.ofFail f2)
      | .ok () => .ok { pb.1 with i := close + 1 }

/-- Fuel-indexed mirror of `Parser.parseEscapedStaged` (lines 802-973). -/
def stagedDecodeAux {S : Singletons} (effects : ParserStringEffects S)
    (q bodyStart close : Nat) :
    Nat → ParserState → Nat → Nat → Nat → Bool → List Nat →
      ScanOutcome ParserState
  | 0, s, _, _, _, _, _ => .outOfFuel s
  | fuel + 1, s, i, o, maxchar, rawHigh, codes =>
      if i ≥ close then
        let s1 := if rawHigh then { s with sawHigh := true } else s
        if rawHigh then
          match ModelFused.bodyNonchar s1.doc bodyStart close with
          | some k => parserFailOutcome s1 sinkReasonNoncharacter k
          | none => stagedFinish effects s1 codes o maxchar close
        else
          stagedFinish effects s1 codes o maxchar close
      else
        let c := parserDocByte s i
        if c < 0x20 then
          parserFailOutcome s sinkReasonControlCharacter i
        else if c ≠ 0x5C then
          if c < 0x80 then
            stagedDecodeAux effects q bodyStart close fuel s (i + 1)
              (o + 1) (Nat.max maxchar c.toNat) rawHigh (codes ++ [c.toNat])
          else
            match utf8Step s.doc i close with
            | none =>
                let sBad := { s with sawHigh := true }
                parserFailOutcome sBad sinkReasonBadUtf8 s.n
            | some (cp, k) =>
                stagedDecodeAux effects q bodyStart close fuel s (i + k)
                  (o + 1) (Nat.max maxchar cp) true (codes ++ [cp])
        else
          let qpos := i
          let i1 := i + 1
          if i1 ≥ s.n then
            parserFailOutcome s sinkReasonUnexpectedEnd q
          else
            let e := parserDocByte s i1
            if e = 0x75 then
              match parserStagedUnicodeEscape s q qpos i1 with
              | .error (reason, off) =>
                  parserFailOutcome s reason off
              | .ok (cp, next) =>
                  if IsNoncharacter cp then
                    parserFailOutcome s sinkReasonNoncharacter qpos
                  else
                    stagedDecodeAux effects q bodyStart close fuel s next
                      (o + 1) (Nat.max maxchar cp) rawHigh (codes ++ [cp])
            else
              let cp? : Option Nat :=
                if e = 0x22 then some 0x22
                else if e = 0x5C then some 0x5C
                else if e = 0x2F then some 0x2F
                else if e = 0x62 then some 0x08
                else if e = 0x66 then some 0x0C
                else if e = 0x6E then some 0x0A
                else if e = 0x72 then some 0x0D
                else if e = 0x74 then some 0x09
                else none
              match cp? with
              | none => parserFailOutcome s sinkReasonBadEscape qpos
              | some cp =>
                  stagedDecodeAux effects q bodyStart close fuel s (i1 + 1)
                    (o + 1) (Nat.max maxchar cp) rawHigh (codes ++ [cp])

/-- `Parser.codeBuf`/`Parser.parseEscapedStaged` entry with the inline 64-code
stack slice or the heap code buffer. -/
noncomputable def parseEscapedStagedSource {S : Singletons}
    (effects : ParserStringEffects S) (s : ParserState)
    (q bodyStart close : Nat) : ScanOutcome ParserState :=
  let maxCodes := close - bodyStart + 1
  if maxCodes ≤ 64 then
    stagedDecodeAux effects q bodyStart close (s.n + 1) s bodyStart 0 0 false []
  else
    match codeBufSource effects.A s.mem s.snk.base.scratch maxCodes
        true (fun _ => 0) with
    | .ok _slot _len scratch' mem' =>
        let s1 :=
          { s with mem := mem',
                   snk := { s.snk with base :=
                     { s.snk.base with scratch := scratch' } } }
        stagedDecodeAux effects q bodyStart close (s.n + 1) s1 bodyStart 0 0
          false []
    | .fail mem' =>
        .error { s with mem := mem' } (ScanError.ofFail .noMemory)
    | .alignmentFault =>
        .error s (ScanError.ofFail .noMemory)
    | .overflow =>
        .error s (ScanError.ofFail .noMemory)

/-! ## Plain path and public source model -/

def parseStringPlainConstruct {S : Singletons}
    (effects : ParserStringEffects S) (s : ParserState)
    (cacheable cacheKeys high : Bool) (close bodyStart len : Nat)
    (body : List UInt8) : ScanOutcome ParserState :=
  if high then
    match parseStringHighSource effects s bodyStart close cacheKeys with
    | .ok t => .ok { t with i := close + 1 }
    | .error t e => .error t e
    | .outOfFuel t => .outOfFuel t
  else
    match effects.newAscii s body with
    | .error f =>
        let pb := effects.pushBuilt s (.error f)
        match pb.2 with
        | .error f2 => .error pb.1 (ScanError.ofFail f2)
        | .ok () => .ok { pb.1 with i := close + 1 }
    | .ok (s1, obj) =>
        let pb := effects.pushBuilt s1 (.ok obj)
        match pb.2 with
        | .error f2 => .error pb.1 (ScanError.ofFail f2)
        | .ok () =>
            let s2 := pb.1
            let s3 :=
              if cacheKeys then
                let s3a :=
                  if cacheable then effects.rememberKey s2 body len obj else s2
                if len ≤ keyCacheMaxLen then
                  effects.cacheStore s3a body len obj
                else s3a
              else s2
            .ok { s3 with i := close + 1 }

def parseStringPlainAfterFind {S : Singletons}
    (effects : ParserStringEffects S) (s1 : ParserState)
    (cacheable cacheKeys high : Bool) (close bodyStart len : Nat)
    (body : List UInt8) : ScanOutcome ParserState :=
  let gate := cacheKeys && !high && decide (len ≤ keyCacheMaxLen)
  if gate then
    let kl := effects.cacheLookup s1 body len
    let s2 := kl.2
    match kl.1 with
    | some key =>
        let pc := effects.pushCached s2 key
        match pc.2 with
        | .ok () =>
            let s3 :=
              if cacheable then effects.rememberKey pc.1 body len key else pc.1
            .ok { s3 with i := close + 1 }
        | .error f => .error pc.1 (ScanError.ofFail f)
    | none =>
        parseStringPlainConstruct effects s2 cacheable cacheKeys high close
          bodyStart len body
  else
    parseStringPlainConstruct effects s1 cacheable cacheKeys high close
      bodyStart len body

def parseStringPlainSource {S : Singletons}
    (effects : ParserStringEffects S) (s0 : ParserState)
    (cacheKeys high : Bool) (close bodyStart len : Nat)
    (body : List UInt8) : ScanOutcome ParserState :=
  let cacheable :=
    if cacheKeys then
      decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
    else false
  if cacheable then
    let fk := FusedFindKeyDenotes s0.snk.base body len
    let s1 := { s0 with snk := { s0.snk with base := fk.2 } }
    match fk.1 with
    | some key =>
        let pc := effects.pushCached s1 key
        match pc.2 with
        | .ok () => .ok { pc.1 with i := close + 1 }
        | .error f => .error pc.1 (ScanError.ofFail f)
    | none =>
        parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
          bodyStart len body
  else
    parseStringPlainAfterFind effects s0 cacheable cacheKeys high close
      bodyStart len body

/-- Full source model of `Parser.parseString` (lines 659-767). -/
noncomputable def parseStringSource {S : Singletons}
    (effects : ParserStringEffects S) (s : ParserState)
    (cacheKeys : Bool) : ScanOutcome ParserState :=
  let q := s.i
  let bodyStart := q + 1
  match parserStringScanSource effects s q with
  | .accepted s' => .ok s'
  | .error s' e => .error s' e
  | .done s0 close special high =>
      if ¬ special then
        let len := close - bodyStart
        let body := parserBodyBytes s0 bodyStart close
        parseStringPlainSource effects s0 cacheKeys high close bodyStart len body
      else
        parseEscapedStagedSource effects s0 q bodyStart close

/-- Public adapter exposing the source model at the parser helper boundary. -/
noncomputable def parseStringSourceAdapter {S : Singletons}
    (effects : ParserStringEffects S) (_hA : effects.A.Admissible)
    (s : ParserState) (cacheKeys : Bool) : ScanOutcome ParserState :=
  parseStringSource effects s cacheKeys

/-! ## Source-pin exact statements -/

theorem parserStringSourcePins_fastCodes_exact :
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.fastCodes" ∧ p.startLine = 543 ∧
        p.endLine = 546 ∧
        p.sliceSha256 =
          "c1259e939df9ed05e2798ef0155ce7da0a5242fc03aa1475e4a754b511f400f0"))
      = true := by
  decide

theorem parserStringSourcePins_fastEscaped_exact :
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.fastEscaped" ∧ p.startLine = 553 ∧
        p.endLine = 654 ∧
        p.sliceSha256 =
          "ed653d32985cd716b9ce8e14bf6390093c5d8fb1ba70483f6e948497ec392ac1"))
      = true := by
  decide

theorem parserStringSourcePins_parseString_exact :
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseString" ∧ p.startLine = 659 ∧
        p.endLine = 767 ∧
        p.sliceSha256 =
          "5f5893bf89865903ad150caebe42760238920d422b38fa1ae4f4f22204424c4d"))
      = true := by
  decide

theorem parserStringSourcePins_parseStringHigh_exact :
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseStringHigh" ∧ p.startLine = 771 ∧
        p.endLine = 798 ∧
        p.sliceSha256 =
          "9a6907414d2be4a6218b8e43e566116ddd839fc977a88065f6453f60b57a6adb"))
      = true := by
  decide

theorem parserStringSourcePins_parseEscapedStaged_exact :
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseEscapedStaged" ∧ p.startLine = 802 ∧
        p.endLine = 973 ∧
        p.sliceSha256 =
          "668e629861fa1a84b8c31e6d4fff38e3d7f1c969057057172a977956661066d3"))
      = true := by
  decide

theorem parserStringSourcePins_exact :
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseString" ∧ p.startLine = 659 ∧
        p.endLine = 767 ∧
        p.sliceSha256 =
          "5f5893bf89865903ad150caebe42760238920d422b38fa1ae4f4f22204424c4d"))
      = true ∧
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.fastCodes" ∧ p.startLine = 543 ∧
        p.endLine = 546 ∧
        p.sliceSha256 =
          "c1259e939df9ed05e2798ef0155ce7da0a5242fc03aa1475e4a754b511f400f0"))
      = true ∧
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.fastEscaped" ∧ p.startLine = 553 ∧
        p.endLine = 654 ∧
        p.sliceSha256 =
          "ed653d32985cd716b9ce8e14bf6390093c5d8fb1ba70483f6e948497ec392ac1"))
      = true ∧
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseStringHigh" ∧ p.startLine = 771 ∧
        p.endLine = 798 ∧
        p.sliceSha256 =
          "9a6907414d2be4a6218b8e43e566116ddd839fc977a88065f6453f60b57a6adb"))
      = true ∧
    parserHelperSourcePins.any (fun p => decide (
      p.symbol = "Parser.parseEscapedStaged" ∧ p.startLine = 802 ∧
        p.endLine = 973 ∧
        p.sliceSha256 =
          "668e629861fa1a84b8c31e6d4fff38e3d7f1c969057057172a977956661066d3"))
      = true := by
  decide

/-! ## Call contract and exact denotation -/

/-- Bytes of `[start, start+len)` containing a byte ≥ 0x80. -/
def parserAnyHighByte (s : ParserState) (start len : Nat) : Bool :=
  (List.range len).any (fun k => decide (0x80 ≤ (parserDocByte s (start + k)).toNat))

/-- Source special-byte presence before the closing quote. -/
def parserStringBodyHasSpecial (s : ParserState) (bodyStart close : Nat) : Bool :=
  (List.range (close - bodyStart)).any (fun k =>
    let b := parserDocByte s (bodyStart + k)
    decide (b = 0x5C ∨ b < 0x20))

/-- Source block-load high model: a full 32-byte block loaded before the
closing quote contributes every byte of that block, including bytes after the
quote; the scalar tail contributes only body bytes. -/
def parserStringPlainBlockHigh (s : ParserState) (bodyStart close : Nat) : Bool :=
  let rec aux : Nat → Nat → Bool
    | 0, i => parserAnyHighByte s i (close - i)
    | fuel + 1, i =>
        if i + 32 ≤ s.n then
          if close < i + 32 then parserAnyHighByte s i 32
          else parserAnyHighByte s i 32 || aux fuel (i + 32)
        else parserAnyHighByte s i (close - i)
  aux (s.n + 1) bodyStart

/-- Exact source `saw_high` contribution for an accepted string ending at
`next` (`close = next - 1`). -/
def parserStringSourceHigh (s : ParserState) (next : Nat) : Bool :=
  let bodyStart := s.i + 1
  let close := next - 1
  if parserStringBodyHasSpecial s bodyStart close then
    parserAnyHighByte s bodyStart (close - bodyStart)
  else
    parserStringPlainBlockHigh s bodyStart close

/-- Exact document/outcome denotation of `Parser.parseString`: a model
`.done` string step matches an accepted source outcome with the constructed DOM
value and received fields; model refusals match the exact source refusal
records. -/
def ParseStringOutcomeDenotes (S : Singletons) (s : ParserState)
    (cacheKeys : Bool) (r : ScanOutcome ParserState)
    (m : ModelFused.Step (ModelFused.Parsed s.i)) : Prop :=
  match m, r with
  | .done p, .ok t =>
      (∃ cs : List Nat, p.value = .string cs) ∧
      t.i = p.next ∧
      (s.sawHigh = true → t.sawHigh = true) ∧
      t.doc = s.doc ∧ t.n = s.n ∧
      t.refusal = s.refusal ∧ t.cacheOn = s.cacheOn ∧
      (cacheKeys = false → t.keyCache = s.keyCache) ∧
      ParserInv S t ∧
      ∃ slot, ParserRootSlot t.snk slot ∧
        (ParserValueDenotes S t.mem t.snk slot p.value ∨
         ParserNullPlaceholder t.snk slot)
  | .done p, .error t .noMemory =>
      t.i = s.i ∧ t.doc = s.doc ∧ t.n = s.n ∧
      t.refusal = s.refusal ∧ t.cacheOn = s.cacheOn ∧
      (cacheKeys = false → t.keyCache = s.keyCache) ∧
      ParserInv S t
  | .bad rr, .error t .noMemory =>
      t.i = s.i ∧ t.doc = s.doc ∧ t.n = s.n ∧
      t.refusal = s.refusal ∧ t.cacheOn = s.cacheOn ∧
      (cacheKeys = false → t.keyCache = s.keyCache) ∧
      ParserInv S t
  | .bad rr, .error t e =>
      e = .refused ∧
      t.refusal = parserRefusalOfModel s rr ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧
      t.cacheOn = s.cacheOn ∧
      (cacheKeys = false → t.keyCache = s.keyCache)
  | .depth o, .error t .noMemory =>
      t.i = s.i ∧ t.doc = s.doc ∧ t.n = s.n ∧
      t.refusal = s.refusal ∧ t.cacheOn = s.cacheOn ∧
      (cacheKeys = false → t.keyCache = s.keyCache) ∧
      ParserInv S t
  | .depth o, .error t e =>
      e = .refused ∧
      t.refusal = parserDepthRefusalOfModel s o ∧
      t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧
      t.cacheOn = s.cacheOn ∧
      (cacheKeys = false → t.keyCache = s.keyCache)
  | .exhausted, .outOfFuel t =>
      t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn
  | _, _ => False

def ParserCacheStringHitAgreement (S : Singletons)
    (effects : ParserStringEffects S) (s : ParserState) : Prop :=
  (∀ (bytes : List UInt8) (len : Nat) (key : ObjId)
    (st st' : ParserState),
    st.snk.base.refs.inv.heap = s.snk.base.refs.inv.heap →
    st.keyCache = s.keyCache →
    effects.cacheLookup st bytes len = (some key, st') →
    ∃ (c : HeapObject) (ps : PyStr),
      s.snk.base.refs.inv.heap.lookup key = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len = none) ∧
  (∀ (bytes : List UInt8) (len : Nat) (key : ObjId),
    (FusedFindKeyDenotes s.snk.base bytes len).1 = some key →
    ∃ e : KeyEntry,
      (∃ kc : KeyCacheState,
        s.snk.base.keyCache = some kc ∧ e ∈ kc.slots.filterMap id) ∧
      e.obj = key ∧ e.len = len ∧ e.bytes.take len = bytes.take len ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len = none)

/-! ## Stack/root shape helpers -/

def HeapObjPres (s t : ParserState) : Prop :=
  ∀ (x : ObjId) (c : HeapObject),
    s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj

private theorem HeapObjPres.refl (s : ParserState) : HeapObjPres s s := by
  intro x c h
  exact ⟨c, h, rfl⟩

private theorem HeapObjPres.trans {s t u : ParserState}
    (hst : HeapObjPres s t) (htu : HeapObjPres t u) : HeapObjPres s u := by
  intro x c hx
  rcases hst x c hx with ⟨c1, h1, e1⟩
  rcases htu x c1 h1 with ⟨c2, h2, e2⟩
  exact ⟨c2, h2, e2.trans e1⟩

private theorem HeapObjPres.of_inv_eq {s t : ParserState}
    (hinv : t.snk.base.refs.inv = s.snk.base.refs.inv) : HeapObjPres s t := by
  intro x c h
  rw [hinv]
  exact ⟨c, h, rfl⟩

def HeapFinalPres (s t : ParserState) : Prop :=
  ∀ (x : ObjId) (c : HeapObject),
    s.snk.base.refs.inv.heap.lookup x = some c →
      (∃ c' : HeapObject,
        t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∨
      (t.snk.base.refs.inv.heap.lookup x = none ∧
        (∀ r : ObjId, s.snk.base.refs.root = some r -> x ≠ r) ∧
        x ∉ s.snk.base.refs.stack.filterMap id ∧
        ∃ bytes len, keyCacheStoreOld s.keyCache bytes len = some x)

private theorem HeapFinalPres.of_heapObjPres {s t : ParserState}
    (h : HeapObjPres s t) : HeapFinalPres s t := by
  intro x c hx
  left
  exact h x c hx

private def HeapEvictPres (s t : ParserState) (bytes : List UInt8)
    (len : Nat) : Prop :=
  ∀ (x : ObjId) (c : HeapObject),
    s.snk.base.refs.inv.heap.lookup x = some c →
      (∃ c' : HeapObject,
        t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∨
      (t.snk.base.refs.inv.heap.lookup x = none ∧
        s.snk.base.refs.inv.owned.occurs x = 1 ∧
        ∃ old : ObjId,
          keyCacheStoreOld s.keyCache bytes len = some old ∧ x = old)

private theorem keyCacheStoreOld_congr {kc1 kc2 : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat}
    (hs : kc1.single = kc2.single) (ht : kc1.table = kc2.table) :
    keyCacheStoreOld kc1 bytes len = keyCacheStoreOld kc2 bytes len := by
  unfold keyCacheStoreOld keyCacheTableCandidate keyCacheTableSlot
  rw [hs, ht]

private abbrev SameStackRootFrames (s t : ParserState) : Prop :=
  t.snk.base.refs.stack = s.snk.base.refs.stack ∧
  t.snk.base.refs.root = s.snk.base.refs.root ∧
  t.snk.base.frames = s.snk.base.frames ∧
  t.keyCache.single = s.keyCache.single ∧
  t.keyCache.table = s.keyCache.table ∧
  HeapObjPres s t

private theorem SameStackRootFrames.refl (s : ParserState) :
    SameStackRootFrames s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, HeapObjPres.refl s⟩

private theorem HeapFinalPres.congr_base {s s' t : ParserState}
    (hsr : SameStackRootFrames s s') (h : HeapFinalPres s' t) :
    HeapFinalPres s t := by
  intro x c hx
  rcases hsr.2.2.2.2.2 x c hx with ⟨c1, h1, e1⟩
  rcases h x c1 h1 with hl | hr
  · left
    rcases hl with ⟨c2, h2, e2⟩
    exact ⟨c2, h2, e2.trans e1⟩
  · right
    rcases hr with ⟨hnone, hroot, hstack, hbytes⟩
    refine ⟨hnone, ?_, ?_, ?_⟩
    · intro r hr
      exact hroot r (by rw [hsr.2.1]; exact hr)
    · intro hmem
      apply hstack
      simpa [hsr.1] using hmem
    · rcases hbytes with ⟨bytes, len, hkey⟩
      refine ⟨bytes, len, ?_⟩
      have hko : keyCacheStoreOld s.keyCache bytes len =
          keyCacheStoreOld s'.keyCache bytes len :=
        keyCacheStoreOld_congr (bytes := bytes) (len := len)
          hsr.2.2.2.1.symm hsr.2.2.2.2.1.symm
      rw [hko]
      exact hkey

private theorem SameStackRootFrames.trans {s t u : ParserState}
    (hst : SameStackRootFrames s t) (htu : SameStackRootFrames t u) :
    SameStackRootFrames s u := by
  rcases hst with ⟨hs1, hr1, hf1, hk1s, hk1t, hh1⟩
  rcases htu with ⟨hs2, hr2, hf2, hk2s, hk2t, hh2⟩
  exact ⟨hs2.trans hs1, hr2.trans hr1, hf2.trans hf1,
    hk2s.trans hk1s, hk2t.trans hk1t, HeapObjPres.trans hh1 hh2⟩

private theorem single_getD_some_mem_ids_local {kc : GlobalKeyCache} {b : Nat}
    {obj : ObjId} (hb : b < kc.single.length)
    (h : kc.single.getD b none = some obj) :
    obj ∈ kc.ids := by
  have hmem : kc.single.getD b none ∈ kc.single :=
    list_getD_mem (d := (none : Option ObjId)) hb
  have hmemSome : some obj ∈ kc.single := by rw [← h]; exact hmem
  unfold GlobalKeyCache.ids GlobalKeyCache.singleIds
  apply List.mem_append.mpr
  apply Or.inr
  rw [List.mem_filterMap]
  exact ⟨some obj, hmemSome, rfl⟩

private theorem keyCacheStoreOld_mem_ids_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {o : ObjId}
    (hsingleLen : kc.single.length = keyCacheSingleLen)
    (htableLen : kc.table.length = keyCacheSlots)
    (h : keyCacheStoreOld kc bytes len = some o) : o ∈ kc.ids := by
  by_cases hsingle : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128
  · rcases hsingle with ⟨rfl, b, rest, rfl, hb⟩
    have hget : keyCacheStoreOld kc (b :: rest) 1 =
        kc.single.getD b.toNat none := by
      unfold keyCacheStoreOld
      simp [hb]
    rw [hget] at h
    have hbLen : b.toNat < kc.single.length := by
      rw [hsingleLen]
      simpa [keyCacheSingleLen] using hb
    exact single_getD_some_mem_ids_local hbLen h
  · have hget : keyCacheStoreOld kc bytes len =
        (keyCacheTableCandidate kc bytes len).obj := by
      unfold keyCacheStoreOld
      cases len with
      | zero => rfl
      | succ n =>
          cases n with
          | zero =>
              cases bytes with
              | nil => rfl
              | cons b rest =>
                  have hb : ¬ b.toNat < 128 := by
                    intro hb
                    exact hsingle ⟨rfl, b, rest, rfl, hb⟩
                  simp [hb]
          | succ m => rfl
    rw [hget] at h
    have hidx : keyCacheSlotOfHash (keyCacheHash bytes len) < kc.table.length := by
      rw [htableLen]
      exact keyCacheSlotOfHash_lt _
    have hmem : keyCacheTableCandidate kc bytes len ∈ kc.table := by
      unfold keyCacheTableCandidate keyCacheTableSlot
      exact list_getD_mem (d := emptyKeyCacheSlot) hidx
    unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
    apply List.mem_append.mpr
    apply Or.inl
    rw [List.mem_filterMap]
    refine ⟨keyCacheTableCandidate kc bytes len, hmem, ?_⟩
    simpa [KeyCacheSlot.objId] using h

private theorem HeapFinalPres.of_evict {S : Singletons}
    {s sp t : ParserState} {bytes : List UInt8} {len : Nat} {o : ObjId}
    (hinv : ParserInv S s)
    (hheap : HeapObjPres s sp)
    (hkeyS : sp.keyCache.single = s.keyCache.single)
    (hkeyT : sp.keyCache.table = s.keyCache.table)
    (hown : ∀ x : ObjId, x ≠ o ->
      sp.snk.base.refs.inv.owned.occurs x =
        s.snk.base.refs.inv.owned.occurs x)
    (hfresh : o ∉ s.snk.base.refs.inv.heap.objects)
    (hevict : HeapEvictPres sp t bytes len) :
    HeapFinalPres s t := by
  intro x c hx
  have hxne : x ≠ o := by
    intro h
    rw [h] at hx
    have hnone := Heap.lookup_eq_none_of_not_mem_objects hfresh
    rw [hnone] at hx
    cases hx
  rcases hheap x c hx with ⟨c1, hsp, hobj1⟩
  rcases hevict x c1 hsp with ⟨c2, ht, hobj2⟩ | ⟨hnone, hownSp, old, holdSp, hxold⟩
  · left
    exact ⟨c2, ht, hobj2.trans hobj1⟩
  · right
    have hcong : keyCacheStoreOld s.keyCache bytes len =
        keyCacheStoreOld sp.keyCache bytes len :=
      (keyCacheStoreOld_congr (bytes := bytes) (len := len)
        hkeyS hkeyT).symm
    have holdS : keyCacheStoreOld s.keyCache bytes len = some x := by
      rw [hcong, holdSp]
      exact congrArg some hxold.symm
    have hmemIds : x ∈ s.keyCache.ids :=
      keyCacheStoreOld_mem_ids_local hinv.keyCacheValid.single_len
        hinv.keyCacheValid.table_len holdS
    have hkcpos : 1 ≤ s.keyCache.ids.occurs x := List.occurs_pos_of_mem hmemIds
    have hownS : s.snk.base.refs.inv.owned.occurs x = 1 := by
      have hswap := hown x hxne
      omega
    have htr0 : s.snk.trackedOccurs x = 0 := by
      have hcomb := hinv.combinedOwned x
      omega
    have hstack0 : s.snk.base.refs.stackIds.occurs x = 0 := by
      have hcomp := parserDom_trackedOccurs_eq_components s.snk x
      cases hk : s.snk.base.keyCache with
      | none =>
          simp only [hk, Nat.add_zero] at hcomp
          omega
      | some k =>
          simp only [hk] at hcomp
          omega
    have hroot0 : s.snk.base.refs.root.toList.occurs x = 0 := by
      have hcomp := parserDom_trackedOccurs_eq_components s.snk x
      cases hk : s.snk.base.keyCache with
      | none =>
          simp only [hk, Nat.add_zero] at hcomp
          omega
      | some k =>
          simp only [hk] at hcomp
          omega
    have hrootNe : s.snk.base.refs.root ≠ some x := by
      intro hroot
      have hmemRoot : x ∈ s.snk.base.refs.root.toList := by
        rw [hroot]
        simp
      have hpos := List.occurs_pos_of_mem hmemRoot
      omega
    refine ⟨hnone, ?_, ?_, ?_⟩
    · intro r hr hxr
      apply hrootNe
      rw [hr, hxr]
    · intro hmemSt
      have hmemIdsSt : x ∈ s.snk.base.refs.stackIds := by
        unfold FusedRefs.stackIds
        exact hmemSt
      have hpos := List.occurs_pos_of_mem hmemIdsSt
      omega
    · exact ⟨bytes, len, holdS⟩

private theorem ParserStringReceiverFrame.stack_eq {s s' : ParserState}
    (h : ParserStringReceiverFrame s s') :
    s'.snk.base.refs.stack = s.snk.base.refs.stack := by
  unfold ParserStringReceiverFrame at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hstk, _, _, _⟩
  exact hstk

private theorem ParserStringReceiverFrame.root_eq {s s' : ParserState}
    (h : ParserStringReceiverFrame s s') :
    s'.snk.base.refs.root = s.snk.base.refs.root := by
  unfold ParserStringReceiverFrame at h
  rcases h with ⟨_, _, _, _, _, _, _, hroot, _, _, _, _⟩
  exact hroot

private theorem ParserStringReceiverFrame.keyCache_eq {s s' : ParserState}
    (h : ParserStringReceiverFrame s s') :
    s'.snk.base.keyCache = s.snk.base.keyCache := by
  unfold ParserStringReceiverFrame at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hkc⟩
  exact hkc

private theorem getLast?_mem_local {α : Type} : ∀ (l : List α) (x : α),
    l.getLast? = some x → x ∈ l := by
  intro l
  induction l with
  | nil =>
      intro x h
      simp at h
  | cons a as ih =>
      intro x h
      cases as with
      | nil =>
          simp only [List.getLast?] at h
          injection h with hx
          subst hx
          simp
      | cons b bs =>
          have h' : (b :: bs).getLast? = some x := by simpa using h
          exact List.mem_cons_of_mem a (ih x h')

private theorem parserInv_rootSlot_live {S : Singletons} {s : ParserState}
    {o : ObjId} (hinv : ParserInv S s)
    (hslot : ParserRootSlot s.snk (some o)) :
    s.snk.base.refs.inv.heap.live o = true := by
  have hms : Invocation.MultiSafe S s.snk.base.refs.inv :=
    hinv.dom.valid.1.1
  have hpos : 0 < s.snk.trackedOccurs o := by
    unfold ParserRootSlot at hslot
    cases hfr : s.snk.base.frames with
    | nil =>
        rw [hfr] at hslot
        have hroot : s.snk.base.refs.root = some o := hslot
        have hmemRoot : o ∈ s.snk.base.refs.root.toList := by
          rw [hroot]
          simp
        have hmem : o ∈ s.snk.trackedIds := by
          unfold FusedDomState.trackedIds
          exact List.mem_append_left _ (List.mem_append_right _ hmemRoot)
        exact List.occurs_pos_of_mem hmem
    | cons f fs =>
        rw [hfr] at hslot
        have hget : s.snk.base.refs.stack.getLast? = some (some o) := hslot
        have hmemSt : some o ∈ s.snk.base.refs.stack :=
          getLast?_mem_local _ _ hget
        have hmemIds : o ∈ s.snk.base.refs.stackIds := by
          unfold FusedRefs.stackIds
          exact List.mem_filterMap.mpr ⟨some o, hmemSt, rfl⟩
        have hmem : o ∈ s.snk.trackedIds := by
          unfold FusedDomState.trackedIds
          exact List.mem_append_left _ (List.mem_append_left _ hmemIds)
        exact List.occurs_pos_of_mem hmem
  have hbound := hinv.dom.trackedBound o
  have hownpos : 0 < s.snk.base.refs.inv.owned.occurs o := by omega
  have hmemOwn := parserDom_occurs_pos_mem hownpos
  exact List.all_eq_true.mp hms.2.2.1 o hmemOwn

private theorem parserInv_set_sawHigh {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) :
    ParserInv S { s with sawHigh := true } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hinv.docShape
  · simpa using hinv.cursorBound
  · simpa [ParserRefusalWellFormed] using hinv.refusalWellFormed
  · simpa using hinv.dom
  · simpa using hinv.keyCacheValid
  · intro o
    simpa using hinv.combinedOwned o

private theorem unicodeNewSuccess_push_pre {S : Singletons} {E : Env}
    {s0 s1 : ParserState} {size maxchar : Int} {r : ApiResult}
    {out : List Arg} {o : ObjId} {st : PyStr}
    (hinv : ParserInv S s0)
    (hsucc : UnicodeNewSuccess E s0.snk.base.refs.inv s1.snk.base.refs.inv
      size maxchar r out o st)
    (hrecv : ParserStringReceiverFrame s0 s1)
    (hkeyCache : s1.keyCache = s0.keyCache) :
    o ∉ s1.snk.base.refs.inv.errRefs ∧
    s1.snk.trackedOccurs o + 1 ≤ s1.snk.base.refs.inv.owned.occurs o ∧
    o ∉ s1.keyCache.ids := by
  let inv0 := s0.snk.base.refs.inv
  have hfresh : o ∉ inv0.heap.objects := hsucc.freshHeap
  have hlive0 : inv0.heap.live o = false := by
    unfold Heap.live
    rw [Heap.lookup_eq_none_of_not_mem_objects hfresh]
    rfl
  have hms : Invocation.MultiSafe S inv0 := hinv.dom.valid.1.1
  have herrLive : inv0.exceptionRefsLive := hms.2.1
  have herr : o ∉ s1.snk.base.refs.inv.errRefs := by
    have hEq : s1.snk.base.refs.inv.errRefs = inv0.errRefs := by
      have hstate : s1.snk.base.refs.inv = inv0.alloc o (.str st) :=
        hsucc.state
      rw [show s1.snk.base.refs.inv = s1.snk.base.refs.inv from rfl]
      rw [hstate]
      unfold Invocation.errRefs Invocation.alloc
      rfl
    rw [hEq]
    intro ho
    have hl := Invocation.errRefs_live_of_exceptionRefsLive herrLive o ho
    rw [hlive0] at hl
    cases hl
  have hkcMem : o ∉ s0.keyCache.ids := by
    intro ho
    have hl := hinv.keyCacheValid.live o ho
    rw [hlive0] at hl
    cases hl
  have hkc1 : o ∉ s1.keyCache.ids := by
    rw [hkeyCache]
    exact hkcMem
  have hown0 : inv0.owned.occurs o = 0 := by
    apply List.occurs_eq_zero_of_not_mem
    intro ho
    have hl := List.all_eq_true.mp hms.2.2.1 o ho
    rw [hlive0] at hl
    cases hl
  have hown1 : s1.snk.base.refs.inv.owned.occurs o = 1 := by
    have hstate : s1.snk.base.refs.inv = inv0.alloc o (.str st) :=
      hsucc.state
    rw [hstate, Invocation.alloc_owned, List.occurs_cons]
    simp [hown0]
  have htr0 : s0.snk.trackedOccurs o = 0 := by
    have hc := hinv.combinedOwned o
    have hle : s0.snk.trackedOccurs o + s0.keyCache.ids.occurs o ≤ 0 := by
      simpa [hown0, inv0] using hc
    omega
  have htr1 : s1.snk.trackedOccurs o = s0.snk.trackedOccurs o := by
    apply parserDom_trackedOccurs_eq_of_stack_root_key
    · exact ParserStringReceiverFrame.stack_eq hrecv
    · exact ParserStringReceiverFrame.root_eq hrecv
    · exact ParserStringReceiverFrame.keyCache_eq hrecv
  have hslack : s1.snk.trackedOccurs o + 1 ≤
      s1.snk.base.refs.inv.owned.occurs o := by
    rw [htr1, htr0, hown1]
    omega
  exact ⟨herr, hslack, hkc1⟩

private theorem alloc_owned_occurs_other {s : Invocation} {o x : ObjId}
    {obj : PyObject} (hx : x ≠ o) :
    (s.alloc o obj).owned.occurs x = s.owned.occurs x := by
  rw [Invocation.alloc_owned, List.occurs_cons,
    if_neg (fun h : o = x => hx h.symm), Nat.zero_add]

private theorem unicodeNewSuccess_owned_other {E : Env}
    {s0 s1 : ParserState} {size maxchar : Int} {r : ApiResult}
    {out : List Arg} {o : ObjId} {st : PyStr}
    (hsucc : UnicodeNewSuccess E s0.snk.base.refs.inv s1.snk.base.refs.inv
      size maxchar r out o st) {x : ObjId} (hx : x ≠ o) :
    s1.snk.base.refs.inv.owned.occurs x = s0.snk.base.refs.inv.owned.occurs x := by
  have hstate : s1.snk.base.refs.inv =
      s0.snk.base.refs.inv.alloc o (.str st) := hsucc.state
  rw [hstate, alloc_owned_occurs_other
    (s := s0.snk.base.refs.inv) (o := o) (x := x) (obj := (.str st)) hx]

private theorem unicodeNewSuccess_heapPres {E : Env}
    {s0 s1 : ParserState} {size maxchar : Int} {r : ApiResult}
    {out : List Arg} {o : ObjId} {st : PyStr}
    (hsucc : UnicodeNewSuccess E s0.snk.base.refs.inv s1.snk.base.refs.inv
      size maxchar r out o st) :
    HeapObjPres s0 s1 := by
  intro x c hx
  refine ⟨c, ?_, rfl⟩
  rw [hsucc.state]
  unfold Invocation.alloc
  exact Heap.lookup_append_of_some hx _

private theorem newAscii_ok_facts {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newAscii s bytes = .ok (s', o)) :
    ParserInv S s' ∧ SameStackRootFrames s s' ∧
      (o ∉ s'.snk.base.refs.inv.errRefs ∧
        s'.snk.trackedOccurs o + 1 ≤
          s'.snk.base.refs.inv.owned.occurs o ∧
        o ∉ s'.keyCache.ids) ∧
      o ∉ s.snk.base.refs.inv.heap.objects := by
  have hok := heff.newAscii_ok hinv h
  unfold ParserNewAsciiStringOk at hok
  rcases hok with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound,
    hcell, hms, himg, hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  exact ⟨hinv',
    ⟨ParserStringReceiverFrame.stack_eq hrecv,
     ParserStringReceiverFrame.root_eq hrecv, hframes,
     congrArg GlobalKeyCache.single hkc, congrArg GlobalKeyCache.table hkc,
     unicodeNewSuccess_heapPres hsucc⟩,
    unicodeNewSuccess_push_pre hinv hsucc hrecv hkc, hsucc.freshHeap⟩

private theorem newAscii_ok_owned_other {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newAscii s bytes = .ok (s', o)) {x : ObjId} (hx : x ≠ o) :
    s'.snk.base.refs.inv.owned.occurs x =
      s.snk.base.refs.inv.owned.occurs x := by
  have hok := heff.newAscii_ok hinv h
  unfold ParserNewAsciiStringOk at hok
  rcases hok with ⟨r, out, st, hsucc, _⟩
  exact unicodeNewSuccess_owned_other hsucc hx

private theorem newUnicodeKnown_ok_facts {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeKnown s bytes nchars maxchar = .ok (s', o)) :
    ParserInv S s' ∧ SameStackRootFrames s s' ∧
      (o ∉ s'.snk.base.refs.inv.errRefs ∧
        s'.snk.trackedOccurs o + 1 ≤
          s'.snk.base.refs.inv.owned.occurs o ∧
        o ∉ s'.keyCache.ids) ∧
      o ∉ s.snk.base.refs.inv.heap.objects := by
  have hok := heff.newUnicodeKnown_ok hinv h
  unfold ParserNewUnicodeKnownOk at hok
  rcases hok with ⟨r, out, st, cs, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, himg, h14, h15, h16, h17, h18, h19, h20, hrecv⟩
  exact ⟨h14,
    ⟨ParserStringReceiverFrame.stack_eq hrecv,
     ParserStringReceiverFrame.root_eq hrecv, h20,
     congrArg GlobalKeyCache.single h18, congrArg GlobalKeyCache.table h18,
     unicodeNewSuccess_heapPres h1⟩,
    unicodeNewSuccess_push_pre hinv h1 hrecv h18, h1.freshHeap⟩

private theorem newUnicodeFromCodes_ok_facts {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {codes : List Nat} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeFromCodes s codes nchars maxchar =
      .ok (s', o)) :
    ParserInv S s' ∧ SameStackRootFrames s s' ∧
      (o ∉ s'.snk.base.refs.inv.errRefs ∧
        s'.snk.trackedOccurs o + 1 ≤
          s'.snk.base.refs.inv.owned.occurs o ∧
        o ∉ s'.keyCache.ids) ∧
      o ∉ s.snk.base.refs.inv.heap.objects := by
  have hok := heff.newUnicodeFromCodes_ok hinv h
  unfold ParserNewUnicodeFromCodesOk at hok
  rcases hok with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, himg, h17, h18, h19,
    h20, h21, h22, h23, hrecv⟩
  exact ⟨h17,
    ⟨ParserStringReceiverFrame.stack_eq hrecv,
     ParserStringReceiverFrame.root_eq hrecv, h23,
     congrArg GlobalKeyCache.single h21, congrArg GlobalKeyCache.table h21,
     unicodeNewSuccess_heapPres h1⟩,
    unicodeNewSuccess_push_pre hinv h1 hrecv h21, h1.freshHeap⟩

private theorem HeapObjPres.compose_fresh {s s1 s' : ParserState} {o : ObjId}
    (hsr : HeapObjPres s s1)
    (hfresh : o ∉ s.snk.base.refs.inv.heap.objects)
    (hp : ∀ (x : ObjId) (c : HeapObject), x ≠ o →
      s1.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) :
    HeapObjPres s s' := by
  intro x c hx
  have hxne : x ≠ o := by
    intro h
    rw [h] at hx
    have hnone := Heap.lookup_eq_none_of_not_mem_objects hfresh
    rw [hnone] at hx
    cases hx
  rcases hsr x c hx with ⟨c1, h1, e1⟩
  rcases hp x c1 hxne h1 with ⟨c2, h2, e2⟩
  exact ⟨c2, h2, e2.trans e1⟩

private theorem pushBuilt_ok_shape {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {o : ObjId} {r : Except Fail Unit}
    (hinv : ParserInv S s)
    (hpre : o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤
        s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids)
    (h : effects.pushBuilt s (.ok o) = (s', r)) :
    match r with
    | .ok () =>
        ParserInv S s' ∧
        s'.snk.base.refs.stack =
          (if s.snk.base.frames = [] then s.snk.base.refs.stack
           else s.snk.base.refs.stack ++ [some o]) ∧
        s'.snk.base.refs.root =
          (if s.snk.base.frames = [] then some o else s.snk.base.refs.root) ∧
        s'.snk.base.frames = s.snk.base.frames ∧
        ParserRootSlot s'.snk (some o) ∧
        o ∉ s'.snk.base.refs.inv.errRefs ∧
        (∀ (x : ObjId) (c : HeapObject), x ≠ o →
          s.snk.base.refs.inv.heap.lookup x = some c →
          ∃ c' : HeapObject,
            s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∧
        (∀ x : ObjId, x ≠ o →
          s'.snk.base.refs.inv.owned.occurs x =
            s.snk.base.refs.inv.owned.occurs x)
    | .error err =>
        err = .noMemory ∧ ParserInv S s' ∧
        s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
        s'.snk.base.refs.root = s.snk.base.refs.root ∧
        s'.snk.base.frames = s.snk.base.frames ∧
        (∀ (x : ObjId) (c : HeapObject), x ≠ o →
          s.snk.base.refs.inv.heap.lookup x = some c →
          ∃ c' : HeapObject,
            s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) ∧
        (∀ x : ObjId, x ≠ o →
          s'.snk.base.refs.inv.owned.occurs x =
            s.snk.base.refs.inv.owned.occurs x) := by
  have hpre' : ∀ o', (Except.ok o : Except Fail ObjId) = .ok o' →
      o' ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o' + 1 ≤
        s.snk.base.refs.inv.owned.occurs o' ∧
      o' ∉ s.keyCache.ids := by
    intro o' ho'
    injection ho' with hEq
    subst hEq
    exact hpre
  have hs := heff.pushBuilt_spec hinv hpre' h
  obtain ⟨hPin, _hdoc, _hn, _hi, _href, _hsaw, _hco, _hk, _hlk,
    hOk, hErrBuilt, hErr, hHeapOk, _hHeapErr, hOwnOk, _hOwnErr⟩ := hs
  have hHeap := hHeapOk o rfl
  have hOwn := hOwnOk o rfl
  cases r with
  | ok u =>
      cases u
      have hk := hOk o rfl rfl
      obtain ⟨_hpend, hfr, herrO, _hslack, _hkc, _hinvEq, hrootSlot,
        hstack, hroot⟩ := hk
      exact ⟨hPin, hstack, hroot, hfr, hrootSlot, herrO, hHeap, hOwn⟩
  | error err =>
      have he := hErr err rfl
      obtain ⟨heq, _hmem, hfr, hstack, hroot⟩ := he
      exact ⟨heq, hPin, hstack, hroot, hfr, hHeap, hOwn⟩

private theorem pushBuilt_ok_keyCache {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {o : ObjId} {r : Except Fail Unit}
    (hinv : ParserInv S s)
    (hpre : o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤
        s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids)
    (h : effects.pushBuilt s (.ok o) = (s', r)) :
    s'.keyCache = s.keyCache := by
  have hpre' : ∀ o', (Except.ok o : Except Fail ObjId) = .ok o' →
      o' ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o' + 1 ≤
        s.snk.base.refs.inv.owned.occurs o' ∧
      o' ∉ s.keyCache.ids := by
    intro o' ho'
    injection ho' with hEq
    subst hEq
    exact hpre
  have hs := heff.pushBuilt_spec hinv hpre' h
  obtain ⟨_, _, _, _, _, _, _, hk, _, _⟩ := hs
  exact hk

private theorem pushBuilt_errorBuilt_shape {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {f : Fail} {r : Except Fail Unit}
    (hinv : ParserInv S s)
    (h : effects.pushBuilt s (.error f) = (s', r)) :
    match r with
    | .ok () =>
        ParserInv S s' ∧
        s'.snk.base.refs.stack =
          (if s.snk.base.frames = [] then s.snk.base.refs.stack
           else s.snk.base.refs.stack ++ [none]) ∧
        s'.snk.base.refs.root =
          (if s.snk.base.frames = [] then none else s.snk.base.refs.root) ∧
        s'.snk.base.frames = markLastFailed s.snk.base.frames ∧
        ParserRootSlot s'.snk none ∧ HeapObjPres s s' ∧
        (∀ x : ObjId, s'.snk.base.refs.inv.owned.occurs x =
          s.snk.base.refs.inv.owned.occurs x)
    | .error err =>
        err = .noMemory ∧ ParserInv S s' ∧
        s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
        s'.snk.base.refs.root = s.snk.base.refs.root ∧
        s'.snk.base.frames = s.snk.base.frames ∧
        HeapObjPres s s' ∧
        (∀ x : ObjId, s'.snk.base.refs.inv.owned.occurs x =
          s.snk.base.refs.inv.owned.occurs x) := by
  have hpre' : ∀ o', (Except.error f : Except Fail ObjId) = .ok o' →
      o' ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o' + 1 ≤
        s.snk.base.refs.inv.owned.occurs o' ∧
      o' ∉ s.keyCache.ids := by
    intro o' ho'
    cases ho'
  have hs := heff.pushBuilt_spec hinv hpre' h
  obtain ⟨hPin, _hdoc, _hn, _hi, _href, _hsaw, _hco, _hk, _hlk,
    hOk, hErrBuilt, hErr, _hHeapOk, hHeapErr, _hOwnOk, hOwnErr⟩ := hs
  have hHeap := hHeapErr f rfl
  have hOwn := hOwnErr f rfl
  cases r with
  | ok u =>
      cases u
      have hk := hErrBuilt f rfl rfl
      obtain ⟨_hpend, hrootSlot, hmark, hstack, hroot⟩ := hk
      exact ⟨hPin, hstack, hroot, hmark, hrootSlot, hHeap, hOwn⟩
  | error err =>
      have he := hErr err rfl
      obtain ⟨heq, _hmem, hfr, hstack, hroot⟩ := he
      exact ⟨heq, hPin, hstack, hroot, hfr, hHeap, hOwn⟩

private theorem pushCached_shape {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {obj : ObjId} {res : Except Fail Unit}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (h : effects.pushCached s obj = (s', res)) :
    match res with
    | .ok () =>
        ParserInv S s' ∧
        s'.snk.base.refs.stack =
          (if s.snk.base.frames = [] then s.snk.base.refs.stack
           else s.snk.base.refs.stack ++ [some obj]) ∧
        s'.snk.base.refs.root =
          (if s.snk.base.frames = [] then some obj else s.snk.base.refs.root) ∧
        s'.snk.base.frames = s.snk.base.frames ∧
        ParserRootSlot s'.snk (some obj) ∧ HeapObjPres s s'
    | .error err =>
        err = .noMemory ∧ s' = s ∧ s'.snk.base.frames = s.snk.base.frames ∧
        HeapObjPres s s' := by
  have hs := heff.pushCached_spec hinv hlive h
  obtain ⟨hPin, hframes, _hdoc, _hn, _hi, _href, _hsaw, _hco, _hk, _hlk,
    hOk, hErr, hHeap⟩ := hs
  cases res with
  | ok u =>
      cases u
      have hk := hOk rfl
      obtain ⟨_hpend, _hown, _hownNe, hstack, hroot⟩ := hk
      have hrootSlot : ParserRootSlot s'.snk (some obj) := by
        unfold ParserRootSlot
        rw [hframes]
        cases hfr : s.snk.base.frames with
        | nil =>
            rw [hroot]
            simp [hfr]
        | cons f fs =>
            rw [hstack]
            simp [hfr, List.getLast?_append]
      exact ⟨hPin, hstack, hroot, hframes, hrootSlot, hHeap⟩
  | error err =>
      obtain ⟨hno, hs⟩ := hErr err rfl
      subst s'
      exact ⟨hno, rfl, rfl, hHeap⟩

private theorem rememberKey_facts {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    let out := effects.rememberKey s bytes len obj
    ParserInv S out ∧ SameStackRootFrames s out ∧
      out.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs ∧
      (∀ x : ObjId, x ≠ obj →
        out.snk.base.refs.inv.owned.occurs x =
          s.snk.base.refs.inv.owned.occurs x) := by
  have hs := heff.rememberKey_spec s bytes len obj hinv hlive
  dsimp only at hs
  obtain ⟨hPin, _hdoc, _hn, _hi, _href, _hsaw, _hco, hk,
    hstack, hroot, hframes, _hpend, herrRefs, hHeap, hOwn⟩ := hs
  exact ⟨hPin,
    ⟨hstack, hroot, hframes, congrArg GlobalKeyCache.single hk,
      congrArg GlobalKeyCache.table hk, hHeap⟩, herrRefs, hOwn⟩

private theorem cacheLookup_facts {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat}
    (hinv : ParserInv S s) (hlen : len ≤ bytes.length) :
    let out := effects.cacheLookup s bytes len
    ParserInv S out.2 ∧ out.2.snk = s.snk ∧
      (∀ key : ObjId, out.1 = some key -> key ∈ s.keyCache.ids) ∧
      HeapObjPres s out.2 ∧
      out.2.keyCache.single = s.keyCache.single ∧
      out.2.keyCache.table = s.keyCache.table := by
  have hs := heff.cacheLookup_spec (s := s) (bytes := bytes) (len := len)
    hinv hlen
  dsimp only at hs
  obtain ⟨hPin, _hdoc, _hn, _hi, _href, _hsaw, _hco, hsnk, _hmem,
    hsingle, htable, _hids, _htorn, _hen, hmemKey⟩ := hs
  refine ⟨hPin, hsnk, hmemKey, ?_, hsingle, htable⟩
  apply HeapObjPres.of_inv_eq
  exact congrArg (fun st : FusedDomState => st.base.refs.inv) hsnk

private theorem cacheStore_facts {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hinv : ParserInv S s) (hlen : len ≤ bytes.length)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (herrObj : obj ∉ s.snk.base.refs.inv.errRefs) :
    let out := effects.cacheStore s bytes len obj
    ParserInv S out ∧
      out.snk.base.refs.stack = s.snk.base.refs.stack ∧
      out.snk.base.refs.root = s.snk.base.refs.root ∧
      out.snk.base.frames = s.snk.base.frames ∧
      HeapEvictPres s out bytes len := by
  have hs := heff.cacheStore_spec (s := s) (bytes := bytes) (len := len)
    (obj := obj) hinv hlen hlive herrObj
  dsimp only at hs
  obtain ⟨hPin, _hdoc, _hn, _hi, _href, _hsaw, _hco, _hen, _hmiss,
    _htd, _hslen, _htlen, hstack, hroot, hframes, _hpend, hHeap⟩ := hs
  exact ⟨hPin, hstack, hroot, hframes, hHeap⟩

private theorem keyCacheLookupAux_ids_local (bytes : List UInt8) (len : Nat)
    (kc : KeyCacheState) (slot fuel : Nat) :
    (keyCacheLookupAux bytes len kc slot fuel).2.ids = kc.ids := by
  induction fuel generalizing slot with
  | zero => rfl
  | succ fuel ih =>
      unfold keyCacheLookupAux
      generalize hget : cacheSlot kc.slots slot = c
      cases c with
      | none =>
          by_cases hload : keyCacheMaxLoad ≤ kc.used
          · simp only [hload, if_true]
            by_cases hdis : keyCacheDisableAfter ≤ kc.missStreak + 1
            · simp [recordCacheMiss, hdis, KeyCacheState.ids]
            · simp [recordCacheMiss, hdis, KeyCacheState.ids]
          · simp [hload, KeyCacheState.ids]
      | some e =>
          dsimp only
          by_cases hmatch : e.matchesB bytes len = true
          · simp only [if_pos hmatch, KeyCacheState.ids]
          · simp only [if_neg hmatch]
            exact ih ((slot + 1) % MemoryBridge.keyCacheSlots)

private theorem FusedFindKeyDenotes_keyCache_none_local {st : FusedBuilderState}
    {bytes : List UInt8} {len : Nat} :
    (FusedFindKeyDenotes st bytes len).2.keyCache = none ↔
      st.keyCache = none := by
  unfold FusedFindKeyDenotes
  by_cases hg : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hg]
  · rw [if_neg hg]
    cases hk : st.keyCache with
    | none => simp [hk]
    | some kc =>
        by_cases hd : kc.disabled = true
        · simp [hk, hd]
        · simp [hk, hd, FusedSetKeyCache]

private theorem FusedFindKeyDenotes_trackedOccurs_local (st : FusedDomState)
    (bytes : List UInt8) (len : Nat) (o : ObjId) :
    ({ st with
        base := (FusedFindKeyDenotes st.base bytes len).2 } : FusedDomState).trackedOccurs o =
      st.trackedOccurs o := by
  rw [parserDom_trackedOccurs_eq_components
      ({ st with base := (FusedFindKeyDenotes st.base bytes len).2 } : FusedDomState) o,
    parserDom_trackedOccurs_eq_components st o]
  unfold FusedFindKeyDenotes
  by_cases hg : ¬ st.base.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hg]
  · rw [if_neg hg]
    cases hk : st.base.keyCache with
    | none =>
        simp [hk]
    | some kc =>
        have hids := keyCacheLookupAux_ids_local bytes len kc
          (keyHashSlot bytes len) MemoryBridge.keyCacheSlots
        by_cases hd : kc.disabled = true
        · simp [hk, hd]
        · simp [hk, hd, FusedSetKeyCache, hids]

private theorem fusedFindKey_parserInv {S : Singletons} {s : ParserState}
    (hinv : ParserInv S s) (bytes : List UInt8) (len : Nat) :
    let out := FusedFindKeyDenotes s.snk.base bytes len
    let s1 := { s with snk := { s.snk with base := out.2 } }
    ParserInv S s1 ∧ SameStackRootFrames s s1 ∧
      (∀ key, out.1 = some key →
        s1.snk.base.refs.inv.heap.live key = true) := by
  let st := s.snk.base
  let out := FusedFindKeyDenotes st bytes len
  let st' := out.2
  let s1 : ParserState := { s with snk := { s.snk with base := st' } }
  have hc := Fused_findKey_contract (S := S) (m := s.mem) (st := st)
    hinv.dom.valid bytes len
  dsimp only at hc
  obtain ⟨hvalid', hrefs', hcap', hon', hframes', hpend', hscratch',
    hcacheEn', hgate', hnone', hdis', hactive', hkcInv'⟩ := hc
  have hstack' : st'.refs.stack = st.refs.stack :=
    congrArg FusedRefs.stack hrefs'
  have hroot' : st'.refs.root = st.refs.root :=
    congrArg FusedRefs.root hrefs'
  have hinvEq : s1.snk.base.refs.inv = s.snk.base.refs.inv := by
    simpa [s1, st', st, out] using congrArg FusedRefs.inv hrefs'
  have hshape : SameStackRootFrames s s1 := by
    refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
    · simpa [s1, st', st, out] using hstack'
    · simpa [s1, st', st, out] using hroot'
    · simpa [s1, st', st, out] using hframes'
    · exact HeapObjPres.of_inv_eq hinvEq
  have htrEq : ∀ x, s1.snk.trackedOccurs x = s.snk.trackedOccurs x := by
    intro x
    simpa [s1, st', st, out] using
      FusedFindKeyDenotes_trackedOccurs_local s.snk bytes len x
  have hdom1 : FusedDomInv S s.mem s1.snk := by
    refine ⟨hinv.dom.wf, hvalid', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [s1, st', st, out, hframes'] using hinv.dom.framesOrdered
    · intro hon
      have honOld : s.snk.base.onHeap = true := by
        have h1 : s1.snk.base.onHeap = true := hon
        simpa [s1, st', st, out, hon'] using h1
      obtain ⟨hpos, p, hsp, hcell⟩ := hinv.dom.heapStack honOld
      refine ⟨?_, p, ?_, ?_⟩
      · have hcapEq : s1.snk.base.stackCap = s.snk.base.stackCap := by
          simp [s1, st', st, out, hcap']
        rw [hcapEq]
        exact hpos
      · simpa [s1] using hsp
      · have hcapEq : s1.snk.base.stackCap = s.snk.base.stackCap := by
          simp [s1, st', st, out, hcap']
        have hrefsEq : s1.snk.base.refs = s.snk.base.refs := by
          simp [s1, st', st, out, hrefs']
        simpa [FusedDomStackCell, hcapEq, hrefsEq] using hcell
    · intro hon
      have honOld : s.snk.base.onHeap = false := by
        have h1 : s1.snk.base.onHeap = false := hon
        simpa [s1, st', st, out, hon'] using h1
      obtain ⟨hsp, hcapCases⟩ := hinv.dom.inlineStack honOld
      refine ⟨?_, ?_⟩
      · simpa [s1] using hsp
      · have hcapEq : s1.snk.base.stackCap = s.snk.base.stackCap := by
          simp [s1, st', st, out, hcap']
        simpa [hcapEq] using hcapCases
    · constructor
      · have hkeyEq : s1.snk.base.keyCache = none ↔
            s.snk.base.keyCache = none := by
          show (FusedFindKeyDenotes st bytes len).2.keyCache = none ↔
            st.keyCache = none
          exact FusedFindKeyDenotes_keyCache_none_local
        rw [hkeyEq]
        simpa [s1] using hinv.dom.cachePtrInv.1
      · intro kc hkc
        cases hk : st.keyCache with
        | none =>
            have hout := hnone' hk
            have h1 : st'.keyCache = none := by
              have h : (FusedFindKeyDenotes st bytes len).2.keyCache =
                  st.keyCache := by
                have hh := congrArg
                  (fun p : Option ObjId × FusedBuilderState => p.2.keyCache) hout
                simpa using hh
              calc
                st'.keyCache =
                    (FusedFindKeyDenotes st bytes len).2.keyCache := by
                  simp [st', out]
                _ = st.keyCache := h
                _ = none := hk
            have hkc' : st'.keyCache = some kc := by
              simpa [s1] using hkc
            rw [h1] at hkc'
            cases hkc'
        | some kc0 =>
            obtain ⟨cp, hcp, hcell⟩ :=
              hinv.dom.cachePtrInv.2 kc0 (by simpa [st] using hk)
            refine ⟨cp, ?_, ?_⟩
            · simpa [s1] using hcp
            · simpa [FusedDomCacheCell, s1] using hcell
    · simpa [s1, st', st, out, hrefs'] using hinv.dom.refsCacheEmpty
    · intro o
      rw [htrEq o, hinvEq]
      exact hinv.dom.trackedBound o
    · intro sp cp hsp hcp
      apply hinv.dom.stackCacheDistinct sp cp
      · simpa [s1] using hsp
      · simpa [s1] using hcp
    · intro sp q hsp hq
      apply hinv.dom.stackScratchDistinct sp q
      · simpa [s1] using hsp
      · simpa [s1, st', st, out, hscratch'] using hq
    · intro cp q hcp hq
      apply hinv.dom.cacheScratchDistinct cp q
      · simpa [s1] using hcp
      · simpa [s1, st', st, out, hscratch'] using hq
  have hinv1 : ParserInv S s1 := by
    refine ⟨?_, ?_, ?_, hdom1, ?_, ?_⟩
    · simpa [s1] using hinv.docShape
    · simpa [s1] using hinv.cursorBound
    · simpa [s1, ParserRefusalWellFormed] using hinv.refusalWellFormed
    · show KeyCacheValid S s1.keyCache s1.snk.base.refs.inv
      rw [hinvEq]
      simpa [s1] using hinv.keyCacheValid
    · intro o
      show s1.snk.trackedOccurs o + s1.keyCache.ids.occurs o ≤
        s1.snk.base.refs.inv.owned.occurs o
      rw [htrEq o, hinvEq]
      simpa [s1] using hinv.combinedOwned o
  have hlive : ∀ key, out.1 = some key →
      s1.snk.base.refs.inv.heap.live key = true := by
    intro key hkey
    have hms : Invocation.MultiSafe S s.snk.base.refs.inv :=
      hinv.dom.valid.1.1
    have hliveOld : s.snk.base.refs.inv.heap.live key = true := by
      cases hk : st.keyCache with
      | none =>
          have hout := hnone' hk
          have h1 : out.1 = none := congrArg Prod.fst hout
          rw [h1] at hkey
          cases hkey
      | some kc =>
          cases hd : kc.disabled with
          | true =>
              have hout := hdis' kc hk hd
              have h1 : out.1 = none := congrArg Prod.fst hout
              rw [h1] at hkey
              cases hkey
          | false =>
              by_cases hg : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
              · have hout := hgate' hg
                have h1 : out.1 = none := congrArg Prod.fst hout
                rw [h1] at hkey
                cases hkey
              · have hen : st.cacheEnabled = true := by
                  cases hce : st.cacheEnabled with
                  | true => rfl
                  | false =>
                      exfalso
                      apply hg
                      exact Or.inl (by simp [hce])
                have hlenMax : len ≤ keyCacheMaxKey := by
                  have hnot : ¬ keyCacheMaxKey < len :=
                    fun hh => hg (Or.inr hh)
                  omega
                have hact := hactive' kc hk hen hlenMax hd
                rcases hact with ⟨hout1, hout2, hmem, hmiss⟩
                have hlk : (keyCacheLookupAux bytes len kc
                    (keyHashSlot bytes len) MemoryBridge.keyCacheSlots).1 = some key := by
                  rw [← hout1]
                  exact hkey
                obtain ⟨e, heSlots, heMatch, heObj⟩ := hmem key hlk
                have hid : key ∈ kc.ids := by
                  unfold KeyCacheState.ids
                  refine List.mem_filterMap.mpr ⟨some e, heSlots, ?_⟩
                  simp [heObj]
                have hpos : 0 < kc.ids.occurs key :=
                  List.occurs_pos_of_mem hid
                have hkcInv := hinv.dom.valid.2.2.2.2.2.2 kc
                  (by simpa [st] using hk)
                have hbound := hkcInv.2.2.2.2 key
                have hownpos : 0 < s.snk.base.refs.inv.owned.occurs key := by
                  omega
                have hmemOwn := parserDom_occurs_pos_mem hownpos
                exact List.all_eq_true.mp hms.2.2.1 key hmemOwn
    rw [hinvEq]
    exact hliveOld
  exact ⟨hinv1, hshape, hlive⟩

private theorem scratchEnsure_ok_fresh_cell_local {A : AllocOp}
    (hA : A.Admissible) {m m' : Mem} {s s' : ScratchState}
    {len : Nat} {slot : Option Ptr}
    (hwf : m.WF) (h : scratchEnsure A m s len = .ok slot s' m') :
    ∀ p : Ptr, slot = some p → s.ptr ≠ some p → m.cells p.prov.id = none := by
  intro p hslot hne
  unfold scratchEnsure at h
  by_cases hfit : len ≤ s.residentCap
  · rw [if_pos hfit] at h
    cases h
    exact absurd hslot hne
  · rw [if_neg hfit] at h
    dsimp only at h
    cases hg : growCapAux (len + 1)
        (if s.cap = 0 then scratchInlineCap else s.cap) len with
    | none => simp [hg] at h
    | some nc =>
        simp only [hg] at h
        cases ha : A.alloc m nc with
        | none => simp [ha] at h
        | some pm =>
            cases pm with
            | mk q m1 =>
                simp only [ha] at h
                have hfresh := (hA m nc q m1 hwf ha).2.2.2.2.2.1
                cases hs : s.ptr with
                | none =>
                    simp only [hs] at h
                    injection h with hslotq _ _
                    rw [← hslotq] at hslot
                    injection hslot with hpq
                    rw [← hpq]
                    exact hfresh
                | some old =>
                    simp only [hs] at h
                    injection h with hslotq _ _
                    rw [← hslotq] at hslot
                    injection hslot with hpq
                    rw [← hpq]
                    exact hfresh

private theorem codeBuf_mem_cells_local {A : AllocOp} (hA : A.Admissible)
    {m m' : Mem} {s s' : ScratchState} {slot : Option Ptr}
    {need len : Nat}
    (hwf : m.WF) (hswf : s.WF m)
    (h : codeBufSource A m s need true (fun _ => 0) =
      .ok slot len s' m') :
    m'.WF ∧ s'.WF m' ∧
      (∀ q : Ptr, s'.ptr = some q →
        (s.ptr = some q) ∨ (slot = some q ∧ s.ptr ≠ some q)) ∧
      (m' = m ∨
        ∃ p : Ptr, slot = some p ∧ s'.ptr = some p ∧
          m.cells p.prov.id = none ∧
          ∀ id : AllocId, id ≠ p.prov.id →
            (∀ old : Ptr, s.ptr = some old → id ≠ old.prov.id) →
            m'.cells id = m.cells id) := by
  obtain ⟨_, hmemWF, hscrWF, _, hcase⟩ :=
    codeBufSource_ok_spec (A := A) hA hwf hswf h
  obtain ⟨_, he, _⟩ := codeBufSource_ok_cases h
  have hfresh : ∀ p : Ptr, slot = some p → s.ptr ≠ some p →
      m.cells p.prov.id = none :=
    fun p hp hne => scratchEnsure_ok_fresh_cell_local hA hwf he p hp hne
  refine ⟨hmemWF, hscrWF, ?_, ?_⟩
  · intro q hq
    rcases hcase with ⟨_, hptrNone, hs'eq, _, _⟩ |
      ⟨p, hslot, hs'eq, _, _, _, _, _, _, _, hreuse⟩
    · rw [hs'eq] at hq
      rw [hptrNone] at hq
      cases hq
    · rw [hs'eq] at hq
      injection hq with hpq
      subst hpq
      rcases hreuse with ⟨hptrP, _, _⟩ | ⟨hne, _⟩
      · exact Or.inl hptrP
      · exact Or.inr ⟨hslot, hne⟩
  · rcases hcase with ⟨_, _, _, hmEq, _⟩ |
      ⟨p, hslot, hs'eq, _, _, _, _, _, _, _, hreuse⟩
    · exact Or.inl hmEq
    · rcases hreuse with ⟨_, _, hmEq⟩ | ⟨hne, hrest⟩
      · exact Or.inl hmEq
      · refine Or.inr ⟨p, hslot, ?_, hfresh p hslot hne, ?_⟩
        · rw [hs'eq]
        · intro id hid hold
          cases hptr : s.ptr with
          | none =>
              have hrest' : ∀ id : AllocId, id ≠ p.prov.id →
                  m'.cells id = m.cells id := by
                rw [hptr] at hrest
                exact hrest
              exact hrest' id hid
          | some old =>
              rw [hptr] at hrest
              exact hrest.2.2 id (hold old hptr) hid

private theorem codeBufSource_parserInv {S : Singletons} {A : AllocOp}
    (hA : A.Admissible) {s : ParserState} (hinv : ParserInv S s)
    {need len : Nat} {slot : Option Ptr} {scr' : ScratchState}
    {mem' : Mem}
    (h : codeBufSource A s.mem s.snk.base.scratch need true
        (fun _ => 0) = .ok slot len scr' mem') :
    let s1 : ParserState := ({ s with mem := mem', snk := { s.snk with base := { s.snk.base with scratch := scr' } } })
    ParserInv S s1 ∧
    s1.snk.base.refs.stack = s.snk.base.refs.stack ∧
    s1.snk.base.refs.root = s.snk.base.refs.root ∧
    s1.snk.base.frames = s.snk.base.frames := by
  let s1 : ParserState := ({ s with mem := mem', snk := { s.snk with base := { s.snk.base with scratch := scr' } } })
  have hscratchOld : s.snk.base.scratch.WF s.mem :=
    hinv.dom.valid.2.2.2.2.2.1
  have he : scratchEnsure A s.mem s.snk.base.scratch
      (need * codeBufElemSize) = .ok slot scr' mem' :=
    (codeBufSource_ok_cases h).2.1
  obtain ⟨hmemWF, hscrWF, hptrCases, hmemCase⟩ :=
    codeBuf_mem_cells_local hA hinv.dom.wf hscratchOld h
  have hcell_pres : ∀ id : AllocId, s.mem.cells id ≠ none →
      (∀ old : Ptr, s.snk.base.scratch.ptr = some old →
        id ≠ old.prov.id) →
      mem'.cells id = s.mem.cells id := by
    intro id hlive hold
    rcases hmemCase with hmEq | ⟨p, _, _, hfreshCell, hpres⟩
    · rw [hmEq]
    · by_cases hidp : id = p.prov.id
      · exfalso
        have hsome : s.mem.cells p.prov.id ≠ none := by
          rw [← hidp]
          exact hlive
        rw [hfreshCell] at hsome
        exact hsome rfl
      · exact hpres id hidp hold
  have hdom' : FusedDomInv S mem' s1.snk := by
    refine ⟨hmemWF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have oldv := hinv.dom.valid
      refine ⟨oldv.1, ?_, ?_, ?_, ?_, hscrWF, ?_⟩
      · simpa [s1] using oldv.2.1
      · simpa [s1] using oldv.2.2.1
      · simpa [s1] using oldv.2.2.2.1
      · intro f hf
        exact oldv.2.2.2.2.1 f hf
      · intro kc hkc
        exact oldv.2.2.2.2.2.2 kc hkc
    · simpa [s1] using hinv.dom.framesOrdered
    · intro hon
      have honOld : s.snk.base.onHeap = true := by
        have h1 : s1.snk.base.onHeap = true := hon
        simpa [s1] using h1
      obtain ⟨hpos, ps, hps, hcell⟩ := hinv.dom.heapStack honOld
      refine ⟨?_, ps, ?_, ?_⟩
      · have hcapEq : s1.snk.base.stackCap = s.snk.base.stackCap := rfl
        rw [hcapEq]
        exact hpos
      · simpa [s1] using hps
      · unfold FusedDomStackCell at hcell ⊢
        rcases hcell with
          ⟨hoff, hwid, hcon, hbor, c, hc, hgen, hown, hext, hrefs,
            hbors, hread⟩
        have hcNonNone : s.mem.cells ps.prov.id ≠ none := by
          rw [hc]
          simp
        have hcellEq := hcell_pres ps.prov.id hcNonNone
          (fun old hold => hinv.dom.stackScratchDistinct ps old hps hold)
        have hread' : ∀ j,
            j < s1.snk.base.refs.stack.length * fusedStackElemSize →
            ps.Readable mem' j := by
          intro j hj
          have hj' : j < s.snk.base.refs.stack.length * fusedStackElemSize := by
            simpa [s1] using hj
          have hr := hread j hj'
          unfold Ptr.Readable at hr ⊢
          rcases hr with ⟨c', hc', hgen', hext', hinit'⟩
          refine ⟨c', ?_, hgen', hext', hinit'⟩
          rw [hcellEq]
          exact hc'
        refine ⟨hoff, hwid, hcon, hbor, c, ?_, hgen, hown, ?_, hrefs,
          hbors, hread'⟩
        · rw [hcellEq]
          exact hc
        · simpa [s1] using hext
    · intro hon
      have honOld : s.snk.base.onHeap = false := by
        have h1 : s1.snk.base.onHeap = false := hon
        simpa [s1] using h1
      obtain ⟨hsp, hcapCases⟩ := hinv.dom.inlineStack honOld
      refine ⟨?_, ?_⟩
      · simpa [s1] using hsp
      · simpa [s1] using hcapCases
    · constructor
      · have hkey : s1.snk.base.keyCache = s.snk.base.keyCache := rfl
        have hcp : s1.snk.cachePtr = s.snk.cachePtr := rfl
        rw [hkey, hcp]
        exact hinv.dom.cachePtrInv.1
      · intro kc hkc
        have hkcOld : s.snk.base.keyCache = some kc := hkc
        obtain ⟨cp, hcp, hcell⟩ := hinv.dom.cachePtrInv.2 kc hkcOld
        refine ⟨cp, ?_, ?_⟩
        · simpa [s1] using hcp
        · unfold FusedDomCacheCell at hcell ⊢
          rcases hcell with
            ⟨hoff, hwid, hcon, hbor, hcapPos, c, hc, hgen, hown, hext,
              hrefs, hbors⟩
          have hcNonNone : s.mem.cells cp.prov.id ≠ none := by
            rw [hc]
            simp
          have hcellEq := hcell_pres cp.prov.id hcNonNone
            (fun old hold => hinv.dom.cacheScratchDistinct cp old hcp hold)
          refine ⟨hoff, hwid, hcon, hbor, ?_, c, ?_, hgen, hown, ?_,
            hrefs, hbors⟩
          · simpa [s1] using hcapPos
          · rw [hcellEq]
            exact hc
          · simpa [s1] using hext
    · simpa [s1] using hinv.dom.refsCacheEmpty
    · intro o
      have htr : s1.snk.trackedOccurs o = s.snk.trackedOccurs o := rfl
      rw [htr]
      exact hinv.dom.trackedBound o
    · intro sp cp hsp hcp
      exact hinv.dom.stackCacheDistinct sp cp
        (by simpa [s1] using hsp) (by simpa [s1] using hcp)
    · intro sp q hsp hq
      have hq' : scr'.ptr = some q := hq
      rcases hptrCases q hq' with hOld | ⟨hslot, hne⟩
      · exact hinv.dom.stackScratchDistinct sp q
          (by simpa [s1] using hsp) hOld
      · have hon : s.snk.base.onHeap = true := by
          cases h : s.snk.base.onHeap with
          | true => rfl
          | false =>
              have hnone := (hinv.dom.inlineStack h).1
              have hsp' : s.snk.stackPtr = some sp := by
                simpa [s1] using hsp
              rw [hnone] at hsp'
              cases hsp'
        obtain ⟨_, ps, hps, hcell⟩ := hinv.dom.heapStack hon
        have hsp' : s.snk.stackPtr = some sp := by simpa [s1] using hsp
        have hspEq : sp = ps := by
          rw [hsp'] at hps
          exact Option.some.inj hps
        unfold FusedDomStackCell at hcell
        rcases hcell with ⟨_, _, _, _, c, hc, _, _, _, _, _, _⟩
        have hcSp : s.mem.cells sp.prov.id = some c := by
          rw [hspEq]
          exact hc
        have hfreshCell :=
          scratchEnsure_ok_fresh_cell_local hA hinv.dom.wf he q hslot hne
        intro hEq
        rw [hEq] at hcSp
        rw [hfreshCell] at hcSp
        cases hcSp
    · intro cp q hcp hq
      have hq' : scr'.ptr = some q := hq
      rcases hptrCases q hq' with hOld | ⟨hslot, hne⟩
      · exact hinv.dom.cacheScratchDistinct cp q
          (by simpa [s1] using hcp) hOld
      · have hcp' : s.snk.cachePtr = some cp := by simpa [s1] using hcp
        have hneKey : s.snk.base.keyCache ≠ none := by
          intro hnone
          have hcpNone := hinv.dom.cachePtrInv.1.mp hnone
          rw [hcp'] at hcpNone
          cases hcpNone
        cases hk : s.snk.base.keyCache with
        | none => exact absurd hk hneKey
        | some kc =>
            obtain ⟨cp0, hcpSome, hcell⟩ := hinv.dom.cachePtrInv.2 kc hk
            have hcpEq : cp = cp0 := by
              rw [hcp'] at hcpSome
              exact Option.some.inj hcpSome
            unfold FusedDomCacheCell at hcell
            rcases hcell with ⟨_, _, _, _, _, c, hc, _, _, _, _, _⟩
            have hcCp : s.mem.cells cp.prov.id = some c := by
              rw [hcpEq]
              exact hc
            have hfreshCell :=
              scratchEnsure_ok_fresh_cell_local hA hinv.dom.wf he q hslot hne
            intro hEq
            rw [hEq] at hcCp
            rw [hfreshCell] at hcCp
            cases hcCp
  have hinv1 : ParserInv S s1 := by
    refine ⟨?_, ?_, ?_, hdom', ?_, ?_⟩
    · simpa [s1] using hinv.docShape
    · simpa [s1] using hinv.cursorBound
    · simpa [s1, ParserRefusalWellFormed] using hinv.refusalWellFormed
    · show KeyCacheValid S s1.keyCache s1.snk.base.refs.inv
      simpa [s1] using hinv.keyCacheValid
    · intro o
      show s1.snk.trackedOccurs o + s1.keyCache.ids.occurs o ≤
        s1.snk.base.refs.inv.owned.occurs o
      have htr : s1.snk.trackedOccurs o = s.snk.trackedOccurs o := rfl
      rw [htr]
      exact hinv.combinedOwned o
  exact ⟨hinv1, rfl, rfl, rfl⟩

private theorem ParserRootSlot.congr_stack_root_frames {s t : ParserState}
    {slot : Option ObjId} (h : SameStackRootFrames s t)
    (hs : ParserRootSlot s.snk slot) :
    ParserRootSlot t.snk slot := by
  rcases h with ⟨hstk, hroot, hfrm, _, _, _⟩
  unfold ParserRootSlot at hs ⊢
  rw [hfrm]
  cases hfr : s.snk.base.frames with
  | nil =>
      simp only [hfr] at hs
      rw [hroot]
      exact hs
  | cons f fs =>
      simp only [hfr] at hs
      rw [hstk]
      exact hs

private theorem ParserRootSlot.of_eq {st st' : FusedDomState} {slot : Option ObjId}
    (hfrm : st'.base.frames = st.base.frames)
    (hstack : st'.base.refs.stack = st.base.refs.stack)
    (hroot : st'.base.refs.root = st.base.refs.root)
    (h : ParserRootSlot st slot) : ParserRootSlot st' slot := by
  unfold ParserRootSlot at h ⊢
  rw [hfrm]
  cases hfr : st.base.frames with
  | nil =>
      simp only [hfr] at h ⊢
      rw [hroot]
      exact h
  | cons f fs =>
      simp only [hfr] at h ⊢
      rw [hstack]
      exact h

private def StringPushedShape (s t : ParserState) : Prop :=
  ∃ slot, ParserRootSlot t.snk slot ∧
    t.snk.base.refs.stack =
      (if s.snk.base.frames = [] then s.snk.base.refs.stack
       else s.snk.base.refs.stack ++ [slot]) ∧
    t.snk.base.refs.root =
      (if s.snk.base.frames = [] then slot else s.snk.base.refs.root) ∧
    t.snk.base.frames =
      (match slot with
       | some _ => s.snk.base.frames
       | none => markLastFailed s.snk.base.frames) ∧
    HeapObjPres s t

private def StringPushedFinal (s t : ParserState) : Prop :=
  ∃ slot, ParserRootSlot t.snk slot ∧
    t.snk.base.refs.stack =
      (if s.snk.base.frames = [] then s.snk.base.refs.stack
       else s.snk.base.refs.stack ++ [slot]) ∧
    t.snk.base.refs.root =
      (if s.snk.base.frames = [] then slot else s.snk.base.refs.root) ∧
    t.snk.base.frames =
      (match slot with
       | some _ => s.snk.base.frames
       | none => markLastFailed s.snk.base.frames) ∧
    HeapFinalPres s t

private theorem StringPushedShape.toFinal {s t : ParserState}
    (h : StringPushedShape s t) : StringPushedFinal s t := by
  rcases h with ⟨slot, hslot, hstack, hroot, hframes, hheap⟩
  exact ⟨slot, hslot, hstack, hroot, hframes,
    HeapFinalPres.of_heapObjPres hheap⟩

private theorem StringPushedShape.pushBuilt_ok {s s1 s2 : ParserState} {o : ObjId}
    (hsr : SameStackRootFrames s s1)
    (hfresh : o ∉ s.snk.base.refs.inv.heap.objects)
    (hstack : s2.snk.base.refs.stack =
      (if s1.snk.base.frames = [] then s1.snk.base.refs.stack
       else s1.snk.base.refs.stack ++ [some o]))
    (hroot : s2.snk.base.refs.root =
      (if s1.snk.base.frames = [] then some o else s1.snk.base.refs.root))
    (hframes : s2.snk.base.frames = s1.snk.base.frames)
    (hslot : ParserRootSlot s2.snk (some o))
    (hheap : ∀ (x : ObjId) (c : HeapObject), x ≠ o →
      s1.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        s2.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) :
    StringPushedShape s s2 := by
  refine ⟨some o, hslot, ?_, ?_, ?_, ?_⟩
  · simpa [hsr.2.2.1, hsr.1] using hstack
  · simpa [hsr.2.2.1, hsr.2.1] using hroot
  · exact hframes.trans hsr.2.2.1
  · exact HeapObjPres.compose_fresh hsr.2.2.2.2.2 hfresh hheap

private theorem StringPushedShape.pushBuilt_error {s s1 s2 : ParserState}
    (hsr : SameStackRootFrames s s1)
    (hstack : s2.snk.base.refs.stack =
      (if s1.snk.base.frames = [] then s1.snk.base.refs.stack
       else s1.snk.base.refs.stack ++ [none]))
    (hroot : s2.snk.base.refs.root =
      (if s1.snk.base.frames = [] then none else s1.snk.base.refs.root))
    (hframes : s2.snk.base.frames = markLastFailed s1.snk.base.frames)
    (hslot : ParserRootSlot s2.snk none)
    (hheap : HeapObjPres s1 s2) :
    StringPushedShape s s2 := by
  refine ⟨none, hslot, ?_, ?_, ?_, ?_⟩
  · simpa [hsr.2.2.1, hsr.1] using hstack
  · simpa [hsr.2.2.1, hsr.2.1] using hroot
  · simpa [hsr.2.2.1] using hframes
  · exact HeapObjPres.trans hsr.2.2.2.2.2 hheap

private def StringStackOutcome (s : ParserState) :
    ScanOutcome ParserState → Prop
  | .ok t => StringPushedFinal s t
  | .error t _ =>
      t.snk.base.refs.stack = s.snk.base.refs.stack ∧
      t.snk.base.refs.root = s.snk.base.refs.root ∧
      t.snk.base.frames = s.snk.base.frames ∧
      HeapFinalPres s t
  | .outOfFuel _ => False

private theorem StringPushedShape.of_same_stack_root_frames {s t u : ParserState}
    (h : StringPushedShape s t) (hsr : SameStackRootFrames t u) :
    StringPushedShape s u := by
  rcases h with ⟨slot, hslot, hstk, hrt, hfrm, hheap⟩
  refine ⟨slot, ParserRootSlot.congr_stack_root_frames hsr hslot,
    hsr.1.trans hstk, hsr.2.1.trans hrt, ?_, ?_⟩
  · rw [hsr.2.2.1]
    exact hfrm
  · exact HeapObjPres.trans hheap hsr.2.2.2.2.2

private theorem StringPushedFinal.congr_base {s s' t : ParserState}
    (hsr : SameStackRootFrames s s') (h : StringPushedFinal s' t) :
    StringPushedFinal s t := by
  rcases h with ⟨slot, hslot, hstk, hrt, hfrm, hheap⟩
  refine ⟨slot, hslot, ?_, ?_, ?_, ?_⟩
  · simpa [hsr.1, hsr.2.2.1] using hstk
  · simpa [hsr.2.1, hsr.2.2.1] using hrt
  · simpa [hsr.2.2.1] using hfrm
  · exact HeapFinalPres.congr_base hsr hheap

private theorem StringPushedShape.congr_base {s s' t : ParserState}
    (hsr : SameStackRootFrames s s') (h : StringPushedShape s' t) :
    StringPushedShape s t := by
  rcases h with ⟨slot, hslot, hstk, hrt, hfrm, hheap⟩
  refine ⟨slot, hslot, ?_, ?_, ?_, ?_⟩
  · simpa [hsr.1, hsr.2.2.1] using hstk
  · simpa [hsr.2.1, hsr.2.2.1] using hrt
  · simpa [hsr.2.2.1] using hfrm
  · exact HeapObjPres.trans hsr.2.2.2.2.2 hheap

private theorem StringStackOutcome.ok_i {s t : ParserState} {i' : Nat}
    (h : StringPushedShape s t) :
    StringStackOutcome s (.ok { t with i := i' }) := by
  change StringPushedFinal s { t with i := i' }
  rcases h with ⟨slot, hslot, hstk, hrt, hfrm, hheap⟩
  exact ⟨slot, hslot, hstk, hrt, hfrm,
    HeapFinalPres.of_heapObjPres hheap⟩

private theorem StringStackOutcome.ok_final {s t : ParserState} {i' : Nat}
    (h : StringPushedFinal s t) :
    StringStackOutcome s (.ok { t with i := i' }) := by
  change StringPushedFinal s { t with i := i' }
  rcases h with ⟨slot, hslot, hstk, hrt, hfrm, hheap⟩
  exact ⟨slot, hslot, hstk, hrt, hfrm, hheap⟩

private theorem StringStackOutcome.error_after_same {s s1 s2 : ParserState}
    {e : ScanError}
    (hsr : SameStackRootFrames s s1)
    (hstk : s2.snk.base.refs.stack = s1.snk.base.refs.stack)
    (hroot : s2.snk.base.refs.root = s1.snk.base.refs.root)
    (hfrm : s2.snk.base.frames = s1.snk.base.frames)
    (hheap : HeapObjPres s1 s2) :
    StringStackOutcome s (.error s2 e) := by
  refine ⟨hstk.trans hsr.1, hroot.trans hsr.2.1, hfrm.trans hsr.2.2.1, ?_⟩
  exact HeapFinalPres.of_heapObjPres
    (HeapObjPres.trans hsr.2.2.2.2.2 hheap)

private theorem StringStackOutcome.error_after_push_ok {s s1 s2 : ParserState}
    {o : ObjId} {e : ScanError}
    (hsr : SameStackRootFrames s s1)
    (hfresh : o ∉ s.snk.base.refs.inv.heap.objects)
    (hstk : s2.snk.base.refs.stack = s1.snk.base.refs.stack)
    (hroot : s2.snk.base.refs.root = s1.snk.base.refs.root)
    (hfrm : s2.snk.base.frames = s1.snk.base.frames)
    (hheap : ∀ (x : ObjId) (c : HeapObject), x ≠ o →
      s1.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        s2.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) :
    StringStackOutcome s (.error s2 e) := by
  refine ⟨hstk.trans hsr.1, hroot.trans hsr.2.1, hfrm.trans hsr.2.2.1, ?_⟩
  exact HeapFinalPres.of_heapObjPres
    (HeapObjPres.compose_fresh hsr.2.2.2.2.2 hfresh hheap)

private theorem StringStackOutcome.congr_base {s s' : ParserState}
    (hsr : SameStackRootFrames s s') {r : ScanOutcome ParserState}
    (h : StringStackOutcome s' r) : StringStackOutcome s r := by
  cases r with
  | ok t =>
      exact StringPushedFinal.congr_base hsr h
  | error t e =>
      rcases h with ⟨hstk, hrt, hfrm, hheap⟩
      exact ⟨hstk.trans hsr.1, hrt.trans hsr.2.1,
        hfrm.trans hsr.2.2.1, HeapFinalPres.congr_base hsr hheap⟩
  | outOfFuel t =>
      exact h

private theorem parserFailOutcome_stack (s : ParserState) (reason offset : Nat) :
    StringStackOutcome s (parserFailOutcome s reason offset) := by
  unfold parserFailOutcome parserFailSource
  dsimp only
  exact ⟨rfl, rfl, rfl,
    HeapFinalPres.of_heapObjPres (HeapObjPres.of_inv_eq rfl)⟩

private theorem parseStringHighSource_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (bodyStart close : Nat) (cacheKeys : Bool)
    (hinv : ParserInv S s) :
    StringStackOutcome s
      (parseStringHighSource effects s bodyStart close cacheKeys) := by
  unfold parseStringHighSource
  dsimp only
  let s1 : ParserState := { s with sawHigh := true }
  have hinv1 : ParserInv S s1 := parserInv_set_sawHigh hinv
  have hsr1 : SameStackRootFrames s s1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, HeapObjPres.refl s⟩
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      exact StringStackOutcome.congr_base hsr1
        (parserFailOutcome_stack s1 sinkReasonBadUtf8 s.n)
  | some cs =>
      dsimp only
      cases hnon : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          exact StringStackOutcome.congr_base hsr1
            (parserFailOutcome_stack s1 sinkReasonNoncharacter k)
      | none =>
          dsimp only
          let body := parserBodyBytes s1 bodyStart close
          let len := close - bodyStart
          cases hnew : effects.newUnicodeKnown s1 body cs.length
              (parserMaxCodePoint cs) with
          | error f =>
              dsimp only
              cases hpb : effects.pushBuilt s1 (.error f) with
              | mk s2 r2 =>
                  cases r2 with
                  | error f2 =>
                      dsimp only
                      have hsh := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (f := f) (r := .error f2) hinv1 hpb
                      rcases hsh with ⟨_, _, hstk, hrt, hfrm, hheap, hown⟩
                      exact StringStackOutcome.error_after_same hsr1
                        hstk hrt hfrm hheap
                  | ok u =>
                      cases u
                      dsimp only
                      have hsh := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (f := f) (r := .ok ()) hinv1 hpb
                      rcases hsh with ⟨_, hstk, hrt, hfrm, hroot, hheap, hown⟩
                      have hshape : StringPushedShape s s2 :=
                        StringPushedShape.pushBuilt_error hsr1 hstk hrt hfrm
                          hroot hheap
                      exact hshape.toFinal
          | ok pair =>
              obtain ⟨s2, obj⟩ := pair
              dsimp only
              obtain ⟨hinv2, hsr2, hpre2, hfresh2⟩ :=
                newUnicodeKnown_ok_facts (effects := effects) heff (s := s1)
                  (s' := s2) hinv1 hnew
              have hsrS2 : SameStackRootFrames s s2 :=
                SameStackRootFrames.trans hsr1 hsr2
              have hfreshS : obj ∉ s.snk.base.refs.inv.heap.objects := by
                simpa [s1] using hfresh2
              cases hpb : effects.pushBuilt s2 (.ok obj) with
              | mk s3 r3 =>
                  cases r3 with
                  | error f2 =>
                      dsimp only
                      have hsh := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := s2) (s' := s3)
                        (o := obj) (r := .error f2) hinv2 hpre2 hpb
                      rcases hsh with ⟨_, _, hstk, hrt, hfrm, hheap, hown⟩
                      exact StringStackOutcome.error_after_push_ok hsrS2
                        hfreshS hstk hrt hfrm hheap
                  | ok u =>
                      cases u
                      dsimp only
                      have hsh := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := s2) (s' := s3)
                        (o := obj) (r := .ok ()) hinv2 hpre2 hpb
                      rcases hsh with ⟨hinv3, hstk3, hrt3, hfrm3, hroot3,
                        herr3, hheap3, hown3⟩
                      have hshape3 : StringPushedShape s s3 :=
                        StringPushedShape.pushBuilt_ok hsrS2 hfreshS hstk3
                          hrt3 hfrm3 hroot3 hheap3
                      by_cases hck : cacheKeys = true
                      · rw [if_pos hck]
                        by_cases hgate :
                            (decide (close - bodyStart ≤ keyCacheMaxKey) &&
                              parserCacheUsable s3) = true
                        · rw [if_pos hgate]
                          have hlive3 : s3.snk.base.refs.inv.heap.live obj = true :=
                            parserInv_rootSlot_live (S := S) hinv3 hroot3
                          have hrk := rememberKey_facts (effects := effects)
                            heff (s := s3) (bytes := body) (len := len)
                            (obj := obj) hinv3 hlive3
                          dsimp only at hrk
                          rcases hrk with ⟨hinvR, hsrR, herrR, hownR⟩
                          have hshapeRK : StringPushedShape s
                              (effects.rememberKey s3 body len obj) :=
                            StringPushedShape.of_same_stack_root_frames
                              hshape3 hsrR
                          exact hshapeRK.toFinal
                        · rw [if_neg hgate]
                          exact hshape3.toFinal
                      · rw [if_neg hck]
                        exact hshape3.toFinal

private theorem parseStringPlainConstruct_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s) (hlenBody : len ≤ body.length) :
    StringStackOutcome s
      (parseStringPlainConstruct effects s cacheable cacheKeys high
        close bodyStart len body) := by
  unfold parseStringPlainConstruct
  by_cases hh : high = true
  · rw [if_pos hh]
    have hsrc := parseStringHighSource_stack (effects := effects) heff
      s bodyStart close cacheKeys hinv
    cases hres : parseStringHighSource effects s bodyStart close cacheKeys with
    | ok t =>
        simp only [hres] at hsrc
        exact hsrc
    | error t e =>
        simp only [hres] at hsrc
        exact hsrc
    | outOfFuel t =>
        simp only [hres] at hsrc
        exact hsrc
  · rw [if_neg hh]
    cases hnew : effects.newAscii s body with
    | error f =>
        dsimp only
        cases hpb : effects.pushBuilt s (.error f) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                have hsh := pushBuilt_errorBuilt_shape (S := S)
                  (effects := effects) heff (s := s) (s' := s2)
                  (f := f) (r := .error f2) hinv hpb
                rcases hsh with ⟨_, _, hstk, hrt, hfrm, hheap, hown⟩
                exact ⟨hstk, hrt, hfrm, HeapFinalPres.of_heapObjPres hheap⟩
            | ok u =>
                cases u
                dsimp only
                have hsh := pushBuilt_errorBuilt_shape (S := S)
                  (effects := effects) heff (s := s) (s' := s2)
                  (f := f) (r := .ok ()) hinv hpb
                rcases hsh with ⟨_, hstk, hrt, hfrm, hroot, hheap, hown⟩
                have hshape : StringPushedShape s s2 :=
                  StringPushedShape.pushBuilt_error (SameStackRootFrames.refl s)
                    hstk hrt hfrm hroot hheap
                exact StringStackOutcome.ok_i (i' := close + 1) hshape
    | ok pair =>
        obtain ⟨s1, obj⟩ := pair
        dsimp only
        obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
          newAscii_ok_facts (effects := effects) heff (s := s)
            (s' := s1) hinv hnew
        cases hpb : effects.pushBuilt s1 (.ok obj) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                have hsh := pushBuilt_ok_shape (S := S)
                  (effects := effects) heff (s := s1) (s' := s2)
                  (o := obj) (r := .error f2) hinv1 hpre1 hpb
                rcases hsh with ⟨_, _, hstk, hrt, hfrm, hheap, hown⟩
                exact StringStackOutcome.error_after_push_ok hsr1 hfresh1
                  hstk hrt hfrm hheap
            | ok u =>
                cases u
                dsimp only
                have hsh := pushBuilt_ok_shape (S := S)
                  (effects := effects) heff (s := s1) (s' := s2)
                  (o := obj) (r := .ok ()) hinv1 hpre1 hpb
                rcases hsh with ⟨hinv2, hstk2, hrt2, hfrm2, hroot2, herr2,
                  hheap2, hown2⟩
                have hshape2 : StringPushedShape s s2 :=
                  StringPushedShape.pushBuilt_ok hsr1 hfresh1 hstk2 hrt2
                    hfrm2 hroot2 hheap2
                have hheapS2 : HeapObjPres s s2 :=
                  HeapObjPres.compose_fresh hsr1.2.2.2.2.2 hfresh1 hheap2
                have hstack2f : s2.snk.base.refs.stack =
                    (if s.snk.base.frames = [] then s.snk.base.refs.stack
                     else s.snk.base.refs.stack ++ [some obj]) := by
                  simpa [hsr1.2.2.1, hsr1.1] using hstk2
                have hroot2f : s2.snk.base.refs.root =
                    (if s.snk.base.frames = [] then some obj
                     else s.snk.base.refs.root) := by
                  simpa [hsr1.2.2.1, hsr1.2.1] using hrt2
                have hfrm2f : s2.snk.base.frames = s.snk.base.frames :=
                  hfrm2.trans hsr1.2.2.1
                have hk2 : s2.keyCache = s1.keyCache :=
                  pushBuilt_ok_keyCache (effects := effects) heff hinv1 hpre1 hpb
                have hkeyS2_single : s2.keyCache.single = s.keyCache.single :=
                  (congrArg GlobalKeyCache.single hk2).trans hsr1.2.2.2.1
                have hkeyS2_table : s2.keyCache.table = s.keyCache.table :=
                  (congrArg GlobalKeyCache.table hk2).trans hsr1.2.2.2.2.1
                have hownS2 : ∀ x : ObjId, x ≠ obj →
                    s2.snk.base.refs.inv.owned.occurs x =
                      s.snk.base.refs.inv.owned.occurs x := by
                  intro x hx
                  exact (hown2 x hx).trans
                    (newAscii_ok_owned_other (effects := effects) heff
                      (s := s) (s' := s1) (bytes := body) (o := obj)
                      hinv hnew hx)
                by_cases hck : cacheKeys = true
                · rw [if_pos hck]
                  by_cases hcacheable : cacheable = true
                  · rw [if_pos hcacheable]
                    have hlive2 : s2.snk.base.refs.inv.heap.live obj = true :=
                      parserInv_rootSlot_live (S := S) hinv2 hroot2
                    have hrk := rememberKey_facts (effects := effects) heff
                      (s := s2) (bytes := body) (len := len) (obj := obj)
                      hinv2 hlive2
                    dsimp only at hrk
                    rcases hrk with ⟨hinvRK, hsrRK, herrRK, hownRK⟩
                    have hshapeRK : StringPushedShape s
                        (effects.rememberKey s2 body len obj) :=
                      StringPushedShape.of_same_stack_root_frames hshape2 hsrRK
                    have hrootRK : ParserRootSlot
                        (effects.rememberKey s2 body len obj).snk
                        (some obj) :=
                      ParserRootSlot.congr_stack_root_frames hsrRK hroot2
                    have hliveRK : (effects.rememberKey s2 body len obj).snk.base.refs.inv.heap.live obj = true :=
                      parserInv_rootSlot_live (S := S) hinvRK hrootRK
                    have herrObjRK : obj ∉
                        (effects.rememberKey s2 body len obj).snk.base.refs.inv.errRefs := by
                      rw [herrRK]
                      exact herr2
                    by_cases hlenk : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenk]
                      have hcst := cacheStore_facts (effects := effects) heff
                        (s := effects.rememberKey s2 body len obj)
                        (bytes := body) (len := len) (obj := obj)
                        hinvRK hlenBody hliveRK herrObjRK
                      dsimp only at hcst
                      rcases hcst with ⟨hinvCT, hstkCT, hrtCT, hfrmCT, hevict⟩
                      have hheapRK : HeapObjPres s
                          (effects.rememberKey s2 body len obj) :=
                        HeapObjPres.trans hheapS2 hsrRK.2.2.2.2.2
                      have hkeyRKs :
                          (effects.rememberKey s2 body len obj).keyCache.single =
                            s.keyCache.single :=
                        hsrRK.2.2.2.1.trans hkeyS2_single
                      have hkeyRKt :
                          (effects.rememberKey s2 body len obj).keyCache.table =
                            s.keyCache.table :=
                        hsrRK.2.2.2.2.1.trans hkeyS2_table
                      have hownRKtot : ∀ x : ObjId, x ≠ obj →
                          (effects.rememberKey s2 body len obj).snk.base.refs.inv.owned.occurs x =
                            s.snk.base.refs.inv.owned.occurs x := by
                        intro x hx
                        exact (hownRK x hx).trans (hownS2 x hx)
                      have hfinalHeap := HeapFinalPres.of_evict (S := S)
                        (s := s)
                        (sp := effects.rememberKey s2 body len obj)
                        (t := effects.cacheStore
                          (effects.rememberKey s2 body len obj) body len obj)
                        (bytes := body) (len := len) (o := obj)
                        hinv hheapRK hkeyRKs hkeyRKt hownRKtot hfresh1 hevict
                      have hstkCTf : (effects.cacheStore
                          (effects.rememberKey s2 body len obj)
                          body len obj).snk.base.refs.stack =
                          (if s.snk.base.frames = [] then s.snk.base.refs.stack
                           else s.snk.base.refs.stack ++ [some obj]) :=
                        hstkCT.trans (hsrRK.1.trans hstack2f)
                      have hrtCTf : (effects.cacheStore
                          (effects.rememberKey s2 body len obj)
                          body len obj).snk.base.refs.root =
                          (if s.snk.base.frames = [] then some obj
                           else s.snk.base.refs.root) :=
                        hrtCT.trans (hsrRK.2.1.trans hroot2f)
                      have hfrmCTf : (effects.cacheStore
                          (effects.rememberKey s2 body len obj)
                          body len obj).snk.base.frames =
                          s.snk.base.frames :=
                        hfrmCT.trans (hsrRK.2.2.1.trans hfrm2f)
                      have hrootCT : ParserRootSlot
                          (effects.cacheStore
                            (effects.rememberKey s2 body len obj) body len obj).snk
                          (some obj) :=
                        ParserRootSlot.of_eq hfrmCT hstkCT hrtCT hrootRK
                      have hfinal : StringPushedFinal s
                          (effects.cacheStore
                            (effects.rememberKey s2 body len obj) body len obj) :=
                        ⟨some obj, hrootCT, hstkCTf, hrtCTf, hfrmCTf, hfinalHeap⟩
                      exact StringStackOutcome.ok_final (i' := close + 1) hfinal
                    · rw [if_neg hlenk]
                      exact StringStackOutcome.ok_i (i' := close + 1) hshapeRK
                  · rw [if_neg hcacheable]
                    by_cases hlenk : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenk]
                      have hlive2 : s2.snk.base.refs.inv.heap.live obj = true :=
                        parserInv_rootSlot_live (S := S) hinv2 hroot2
                      have hcst := cacheStore_facts (effects := effects) heff
                        (s := s2) (bytes := body) (len := len) (obj := obj)
                        hinv2 hlenBody hlive2 herr2
                      dsimp only at hcst
                      rcases hcst with ⟨hinvCT, hstkCT, hrtCT, hfrmCT, hevict⟩
                      have hfinalHeap := HeapFinalPres.of_evict (S := S)
                        (s := s) (sp := s2)
                        (t := effects.cacheStore s2 body len obj)
                        (bytes := body) (len := len) (o := obj)
                        hinv hheapS2 hkeyS2_single hkeyS2_table hownS2 hfresh1
                        hevict
                      have hstkCTf :
                          (effects.cacheStore s2 body len obj).snk.base.refs.stack =
                            (if s.snk.base.frames = [] then s.snk.base.refs.stack
                             else s.snk.base.refs.stack ++ [some obj]) :=
                        hstkCT.trans hstack2f
                      have hrtCTf :
                          (effects.cacheStore s2 body len obj).snk.base.refs.root =
                            (if s.snk.base.frames = [] then some obj
                             else s.snk.base.refs.root) :=
                        hrtCT.trans hroot2f
                      have hfrmCTf :
                          (effects.cacheStore s2 body len obj).snk.base.frames =
                            s.snk.base.frames :=
                        hfrmCT.trans hfrm2f
                      have hrootCT : ParserRootSlot
                          (effects.cacheStore s2 body len obj).snk (some obj) :=
                        ParserRootSlot.of_eq hfrmCT hstkCT hrtCT hroot2
                      have hfinal : StringPushedFinal s
                          (effects.cacheStore s2 body len obj) :=
                        ⟨some obj, hrootCT, hstkCTf, hrtCTf, hfrmCTf, hfinalHeap⟩
                      exact StringStackOutcome.ok_final (i' := close + 1) hfinal
                    · rw [if_neg hlenk]
                      exact StringStackOutcome.ok_i (i' := close + 1) hshape2
                · rw [if_neg hck]
                  exact StringStackOutcome.ok_i (i' := close + 1) hshape2

private theorem stagedFinish_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (codes : List Nat) (o maxchar close : Nat)
    (hinv : ParserInv S s) :
    StringStackOutcome s (stagedFinish effects s codes o maxchar close) := by
  unfold stagedFinish
  cases hnew : effects.newUnicodeFromCodes s codes o maxchar with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt s (.error f) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 =>
              dsimp only
              have hsh := pushBuilt_errorBuilt_shape (S := S)
                (effects := effects) heff (s := s) (s' := s2)
                (f := f) (r := .error f2) hinv hpb
              rcases hsh with ⟨_, _, hstk, hrt, hfrm, hheap, hown⟩
              exact ⟨hstk, hrt, hfrm, HeapFinalPres.of_heapObjPres hheap⟩
          | ok u =>
              cases u
              dsimp only
              have hsh := pushBuilt_errorBuilt_shape (S := S)
                (effects := effects) heff (s := s) (s' := s2)
                (f := f) (r := .ok ()) hinv hpb
              rcases hsh with ⟨_, hstk, hrt, hfrm, hroot, hheap, hown⟩
              have hshape : StringPushedShape s s2 :=
                StringPushedShape.pushBuilt_error (SameStackRootFrames.refl s)
                  hstk hrt hfrm hroot hheap
              exact StringStackOutcome.ok_i (i' := close + 1) hshape
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      dsimp only
      obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ := newUnicodeFromCodes_ok_facts
        (effects := effects) heff (s := s) (s' := s1) hinv hnew
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 =>
              dsimp only
              have hsh := pushBuilt_ok_shape (S := S)
                (effects := effects) heff (s := s1) (s' := s2)
                (o := obj) (r := .error f2) hinv1 hpre1 hpb
              rcases hsh with ⟨_, _, hstk, hrt, hfrm, hheap, hown⟩
              exact StringStackOutcome.error_after_push_ok hsr1 hfresh1
                hstk hrt hfrm hheap
          | ok u =>
              cases u
              dsimp only
              have hsh := pushBuilt_ok_shape (S := S)
                (effects := effects) heff (s := s1) (s' := s2)
                (o := obj) (r := .ok ()) hinv1 hpre1 hpb
              rcases hsh with ⟨hinv2, hstk2, hrt2, hfrm2, hroot2, herr2,
                hheap2, hown2⟩
              have hshape : StringPushedShape s s2 :=
                StringPushedShape.pushBuilt_ok hsr1 hfresh1 hstk2 hrt2
                  hfrm2 hroot2 hheap2
              exact StringStackOutcome.ok_i (i' := close + 1) hshape

private theorem parserStagedUnicodeEscape_next {s : ParserState}
    {q qpos i1 cp next : Nat}
    (h : parserStagedUnicodeEscape s q qpos i1 = .ok (cp, next)) :
    i1 < next := by
  have solveBody : ∀ hi : Nat,
      (let i2 := i1 + 5
       if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
         if 0xDC00 ≤ hi then
           Except.error (sinkReasonUnpairedSurrogate, qpos)
         else if i2 ≥ s.n then
           Except.error (sinkReasonUnexpectedEnd, q)
         else if parserDocByte s i2 ≠ 0x5C then
           Except.error (sinkReasonUnpairedSurrogate, qpos)
         else if i2 + 1 ≥ s.n then
           Except.error (sinkReasonUnexpectedEnd, q)
         else if parserDocByte s (i2 + 1) ≠ 0x75 then
           Except.error (sinkReasonUnpairedSurrogate, qpos)
         else
           let loResult : Except (Nat × Nat) Nat :=
             if i2 + 5 < s.n then
               match parserHex4At s (i2 + 2) with
               | some hx => Except.ok hx
               | none => Except.error (sinkReasonUnpairedSurrogate, qpos)
             else
               match parserHex4Digits s q i2 sinkReasonUnpairedSurrogate
                   4 2 qpos 0 with
               | .ok lo => Except.ok lo
               | .bad reason off => Except.error (reason, off)
           match loResult with
           | .error err => Except.error err
           | .ok lo =>
               if lo < 0xDC00 ∨ lo > 0xDFFF then
                 Except.error (sinkReasonUnpairedSurrogate, qpos)
               else
                 Except.ok (0x10000 +
                   ((hi - 0xD800) * 1024 + (lo - 0xDC00)), i2 + 6)
       else
         Except.ok (hi, i2)) = Except.ok (cp, next) → i1 < next := by
    intro hi hcur
    dsimp only at hcur
    by_cases hsur : 0xD800 ≤ hi ∧ hi ≤ 0xDFFF
    · rw [if_pos hsur] at hcur
      by_cases hlow : 0xDC00 ≤ hi
      · rw [if_pos hlow] at hcur
        cases hcur
      · rw [if_neg hlow] at hcur
        by_cases hi2n : i1 + 5 ≥ s.n
        · rw [if_pos hi2n] at hcur
          cases hcur
        · rw [if_neg hi2n] at hcur
          by_cases hbs : parserDocByte s (i1 + 5) ≠ 0x5C
          · rw [if_pos hbs] at hcur
            cases hcur
          · rw [if_neg hbs] at hcur
            by_cases hi2n1 : i1 + 5 + 1 ≥ s.n
            · rw [if_pos hi2n1] at hcur
              cases hcur
            · rw [if_neg hi2n1] at hcur
              by_cases hbs2 : parserDocByte s (i1 + 5 + 1) ≠ 0x75
              · rw [if_pos hbs2] at hcur
                cases hcur
              · rw [if_neg hbs2] at hcur
                by_cases hlo4 : i1 + 5 + 5 < s.n
                · rw [if_pos hlo4] at hcur
                  cases hx : parserHex4At s (i1 + 5 + 2) with
                  | none =>
                      rw [hx] at hcur
                      dsimp only at hcur
                      cases hcur
                  | some lo =>
                      rw [hx] at hcur
                      dsimp only at hcur
                      by_cases hbadlo : lo < 0xDC00 ∨ lo > 0xDFFF
                      · rw [if_pos hbadlo] at hcur
                        cases hcur
                      · rw [if_neg hbadlo] at hcur
                        injection hcur with hp
                        injection hp with _ hn
                        omega
                · rw [if_neg hlo4] at hcur
                  cases hx : parserHex4Digits s q (i1 + 5)
                      sinkReasonUnpairedSurrogate 4 2 qpos 0 with
                  | ok lo =>
                      rw [hx] at hcur
                      dsimp only at hcur
                      by_cases hbadlo : lo < 0xDC00 ∨ lo > 0xDFFF
                      · rw [if_pos hbadlo] at hcur
                        cases hcur
                      · rw [if_neg hbadlo] at hcur
                        injection hcur with hp
                        injection hp with _ hn
                        omega
                  | bad reason off =>
                      rw [hx] at hcur
                      dsimp only at hcur
                      cases hcur
    · rw [if_neg hsur] at hcur
      injection hcur with hp
      injection hp with _ hn
      omega
  unfold parserStagedUnicodeEscape at h
  dsimp only at h
  by_cases h4 : i1 + 4 < s.n
  · rw [if_pos h4] at h
    cases hx : parserHex4At s (i1 + 1) with
    | none =>
        rw [hx] at h
        dsimp only at h
        cases h
    | some hi =>
        rw [hx] at h
        dsimp only at h
        exact solveBody hi h
  · rw [if_neg h4] at h
    cases hx : parserHex4Digits s q i1 sinkReasonBadEscape 4 1 qpos 0 with
    | ok hi =>
        rw [hx] at h
        dsimp only at h
        exact solveBody hi h
    | bad reason off =>
        rw [hx] at h
        dsimp only at h
        cases h

private theorem stagedDecodeAux_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (q bodyStart close : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat),
      ParserInv S s -> close ≤ s.n -> close - i < fuel ->
      StringStackOutcome s
        (stagedDecodeAux effects q bodyStart close fuel s i o maxchar
          rawHigh codes) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes hinv hclose hfuel
      simp only [stagedDecodeAux]
      exfalso
      omega
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes hinv hclose hfuel
      simp only [stagedDecodeAux]
      by_cases hge : i ≥ close
      · simp only [if_pos hge]
        by_cases hrh : rawHigh = true
        · simp only [if_pos hrh]
          cases hnon : ModelFused.bodyNonchar
              ({ s with sawHigh := true } : ParserState).doc bodyStart close with
          | some k =>
              simp only [hnon]
              exact StringStackOutcome.congr_base
                (s := s) (s' := { s with sawHigh := true })
                ⟨rfl, rfl, rfl, rfl, rfl, HeapObjPres.of_inv_eq rfl⟩
                (parserFailOutcome_stack { s with sawHigh := true }
                  sinkReasonNoncharacter k)
          | none =>
              simp only [hnon]
              have hinvS : ParserInv S { s with sawHigh := true } :=
                parserInv_set_sawHigh (S := S) hinv
              exact StringStackOutcome.congr_base
                (s := s) (s' := { s with sawHigh := true })
                ⟨rfl, rfl, rfl, rfl, rfl, HeapObjPres.of_inv_eq rfl⟩
                (stagedFinish_stack (effects := effects) heff
                  { s with sawHigh := true } codes o maxchar close hinvS)
        · simp only [if_neg hrh]
          exact stagedFinish_stack (effects := effects) heff s codes o maxchar
            close hinv
      · simp only [if_neg hge]
        have hilt : i < close := by omega
        by_cases hctrl : parserDocByte s i < 0x20
        · simp only [if_pos hctrl]
          exact parserFailOutcome_stack s sinkReasonControlCharacter i
        · simp only [if_neg hctrl]
          by_cases hbs : parserDocByte s i ≠ 0x5C
          · simp only [if_pos hbs]
            by_cases hascii : parserDocByte s i < 0x80
            · simp only [if_pos hascii]
              have hfuel' : close - (i + 1) < fuel := by omega
              exact ih s (i + 1) (o + 1)
                (Nat.max maxchar (parserDocByte s i).toNat) rawHigh
                (codes ++ [(parserDocByte s i).toNat]) hinv hclose hfuel'
            · simp only [if_neg hascii]
              cases hu : ModelFused.utf8Step s.doc i close with
              | none =>
                  simp only [hu]
                  exact StringStackOutcome.congr_base
                    (s := s) (s' := { s with sawHigh := true })
                    ⟨rfl, rfl, rfl, rfl, rfl, HeapObjPres.of_inv_eq rfl⟩
                    (parserFailOutcome_stack { s with sawHigh := true }
                      sinkReasonBadUtf8 s.n)
              | some pk =>
                  obtain ⟨cp, k⟩ := pk
                  simp only [hu]
                  have hk : k ≠ 0 := (ModelFused.utf8Step_forward hu).2.1
                  have hfuel' : close - (i + k) < fuel := by omega
                  exact ih s (i + k) (o + 1) (Nat.max maxchar cp) true
                    (codes ++ [cp]) hinv hclose hfuel'
          · simp only [if_neg hbs]
            try dsimp only
            by_cases hi1 : i + 1 ≥ s.n
            · simp only [if_pos hi1]
              exact parserFailOutcome_stack s sinkReasonUnexpectedEnd q
            · simp only [if_neg hi1]
              by_cases hue : parserDocByte s (i + 1) = 0x75
              · simp only [if_pos hue]
                cases hesc : parserStagedUnicodeEscape s q i (i + 1) with
                | error err =>
                    simp only [hesc]
                    obtain ⟨reason, off⟩ := err
                    exact parserFailOutcome_stack s reason off
                | ok pc =>
                    obtain ⟨cp, next⟩ := pc
                    simp only [hesc]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact parserFailOutcome_stack s sinkReasonNoncharacter i
                    · simp only [if_neg hnc]
                      have hnext := parserStagedUnicodeEscape_next hesc
                      have hfuel' : close - next < fuel := by omega
                      exact ih s next (o + 1) (Nat.max maxchar cp) rawHigh
                        (codes ++ [cp]) hinv hclose hfuel'
              · simp only [if_neg hue]
                try dsimp only
                generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt
                cases hcp_val : cpOpt with
                | none =>
                    simp only [hcp_val]
                    exact parserFailOutcome_stack s sinkReasonBadEscape i
                | some cp =>
                    simp only [hcp_val]
                    have hfuel' : close - (i + 1 + 1) < fuel := by omega
                    exact ih s (i + 1 + 1) (o + 1) (Nat.max maxchar cp)
                      rawHigh (codes ++ [cp]) hinv hclose hfuel'

private theorem parseEscapedStagedSource_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q bodyStart close : Nat)
    (hinv : ParserInv S s) (hclose : close ≤ s.n) :
    StringStackOutcome s (parseEscapedStagedSource effects s q bodyStart close) := by
  unfold parseEscapedStagedSource
  dsimp only
  by_cases hsmall : close - bodyStart + 1 ≤ 64
  · simp only [if_pos hsmall]
    have hfuel : close - bodyStart < s.n + 1 := by omega
    exact stagedDecodeAux_stack (effects := effects) heff q bodyStart close
      (s.n + 1) s bodyStart 0 0 false [] hinv hclose hfuel
  · simp only [if_neg hsmall]
    cases hcb : codeBufSource effects.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len' scratch' mem' =>
        dsimp only
        have hA := heff.alloc_admissible
        have hcbi := codeBufSource_parserInv (S := S) (A := effects.A)
          hA (s := s) hinv hcb
        dsimp only at hcbi
        rcases hcbi with ⟨hinv1, -, -, -⟩
        let s1 : ParserState :=
          { s with mem := mem',
                   snk := { s.snk with base :=
                     { s.snk.base with scratch := scratch' } } }
        have hclose1 : close ≤ s1.n := hclose
        have hfuel : close - bodyStart < s1.n + 1 := by omega
        exact stagedDecodeAux_stack (effects := effects) heff q bodyStart close
          (s.n + 1) s1 bodyStart 0 0 false [] hinv1 hclose1 hfuel
    | fail mem' =>
        dsimp only
        have hm : mem' = s.mem := codeBufSource_fail_unchanged hcb
        subst mem'
        exact ⟨rfl, rfl, rfl,
          HeapFinalPres.of_heapObjPres (HeapObjPres.refl s)⟩
    | alignmentFault =>
        dsimp only
        exact ⟨rfl, rfl, rfl,
          HeapFinalPres.of_heapObjPres (HeapObjPres.refl s)⟩
    | overflow =>
        dsimp only
        exact ⟨rfl, rfl, rfl,
          HeapFinalPres.of_heapObjPres (HeapObjPres.refl s)⟩

private def StringFastShape (S : Singletons) (s : ParserState) :
    FastEscapedResult -> Prop
  | .accepted t => StringPushedShape s t
  | .declined t =>
      ParserInv S t ∧ SameStackRootFrames s t
  | .failed t _ =>
      ParserInv S t ∧
      t.snk.base.refs.stack = s.snk.base.refs.stack ∧
      t.snk.base.refs.root = s.snk.base.refs.root ∧
      t.snk.base.frames = s.snk.base.frames ∧
      HeapObjPres s t

private theorem fastEscapedAux_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (codes : List Nat) (rawHigh : Bool),
      ParserInv S s ->
      StringFastShape S s
        (fastEscapedAux effects q fuel s i o maxchar codes rawHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar codes rawHigh hinv
      simp only [fastEscapedAux]
      exact ⟨hinv, SameStackRootFrames.refl s⟩
  | succ fuel ih =>
      intro s i o maxchar codes rawHigh hinv
      simp only [fastEscapedAux]
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge]
        exact ⟨hinv, SameStackRootFrames.refl s⟩
      · simp only [if_neg hge]
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc]
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc]
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb]
                      have hsh := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s) (s' := s2)
                        (f := f) (r := .error f2) hinv hpb
                      rcases hsh with ⟨_, hInv2, hstk2, hrt2, hfrm2, hheap2, hown2⟩
                      exact ⟨hInv2, hstk2, hrt2, hfrm2, hheap2⟩
                  | ok u =>
                      cases u
                      simp only [hpb]
                      have hsh := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s) (s' := s2)
                        (f := f) (r := .ok ()) hinv hpb
                      rcases hsh with ⟨hInv2, hstk2, hrt2, hfrm2, hroot2,
                        hheap2, hown2⟩
                      have hshape : StringPushedShape s s2 :=
                        StringPushedShape.pushBuilt_error
                          (SameStackRootFrames.refl s) hstk2 hrt2 hfrm2
                          hroot2 hheap2
                      exact hshape
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc]
              obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
                newUnicodeFromCodes_ok_facts (effects := effects) heff
                  (s := s) (s' := s1) hinv hnc
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      simp only [hpb]
                      have hsh := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (o := obj) (r := .error f) hinv1 hpre1 hpb
                      rcases hsh with ⟨_, hInv2, hstk2, hrt2, hfrm2, hheap2, hown2⟩
                      exact ⟨hInv2, hstk2.trans hsr1.1, hrt2.trans hsr1.2.1,
                        hfrm2.trans hsr1.2.2.1,
                        HeapObjPres.compose_fresh hsr1.2.2.2.2.2 hfresh1 hheap2⟩
                  | ok u =>
                      cases u
                      simp only [hpb]
                      have hsh := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (o := obj) (r := .ok ()) hinv1 hpre1 hpb
                      rcases hsh with ⟨hInv2, hstk2, hrt2, hfrm2, hroot2,
                        herr2, hheap2, hown2⟩
                      have hshape : StringPushedShape s s2 :=
                        StringPushedShape.pushBuilt_ok hsr1 hfresh1 hstk2 hrt2
                          hfrm2 hroot2 hheap2
                      exact hshape
        · simp only [if_neg hc]
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl]
            exact ⟨hinv, SameStackRootFrames.refl s⟩
          · simp only [if_neg hctrl]
            by_cases hne : parserDocByte s i ≠ 0x5C
            · simp only [if_pos hne]
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii]
                by_cases ho : o ≥ 64
                · simp only [if_pos ho]
                  exact ⟨hinv, SameStackRootFrames.refl s⟩
                · simp only [if_neg ho]
                  exact ih s (i + 1) (o + 1) maxchar
                    (codes ++ [(parserDocByte s i).toNat]) rawHigh hinv
              · simp only [if_neg hascii]
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu]
                    exact ⟨hinv, SameStackRootFrames.refl s⟩
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact ⟨hinv, SameStackRootFrames.refl s⟩
                    · simp only [if_neg hnc]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        exact ⟨hinv, SameStackRootFrames.refl s⟩
                      · simp only [if_neg ho]
                        exact ih s (i + k) (o + 1) (Nat.max maxchar cp)
                          (codes ++ [cp]) true hinv
            · simp only [if_neg hne]
              try dsimp only
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1]
                exact ⟨hinv, SameStackRootFrames.refl s⟩
              · simp only [if_neg hi1]
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue]
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4]
                    exact ⟨hinv, SameStackRootFrames.refl s⟩
                  · simp only [if_neg h4]
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx]
                        exact ⟨hinv, SameStackRootFrames.refl s⟩
                    | some hi =>
                        simp only [hhx]
                        try dsimp only
                        change StringFastShape S s
                          (match
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                           | none => .declined s
                           | some (cp, next) =>
                               if IsNoncharacter cp then .declined s
                               else if o ≥ 64 then .declined s
                               else
                                 fastEscapedAux effects q fuel s next (o + 1)
                                   (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                   (codes ++ [cp]) rawHigh)
                        cases hres_val :
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                        | none =>
                            simp only [hres_val]
                            exact ⟨hinv, SameStackRootFrames.refl s⟩
                        | some p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hres_val]
                            by_cases hnc : IsNoncharacter cp = true
                            · simp only [if_pos hnc]
                              exact ⟨hinv, SameStackRootFrames.refl s⟩
                            · simp only [if_neg hnc]
                              by_cases ho : o ≥ 64
                              · simp only [if_pos ho]
                                exact ⟨hinv, SameStackRootFrames.refl s⟩
                              · simp only [if_neg ho]
                                exact ih s next (o + 1)
                                  (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                  (codes ++ [cp]) rawHigh hinv
                · simp only [if_neg hue]
                  try dsimp only
                  generalize hcp_def :
                      (if parserDocByte s (i + 1) = 0x22 then some 0x22
                       else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                       else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                       else if parserDocByte s (i + 1) = 0x62 then some 0x08
                       else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                       else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                       else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                       else if parserDocByte s (i + 1) = 0x74 then some 0x09
                       else none) = cpOpt
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val]
                      exact ⟨hinv, SameStackRootFrames.refl s⟩
                  | some cp =>
                      simp only [hcp_val]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        exact ⟨hinv, SameStackRootFrames.refl s⟩
                      · simp only [if_neg ho]
                        exact ih s (i + 1 + 1) (o + 1)
                          (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                          (codes ++ [cp]) rawHigh hinv

private theorem fastEscapedSource_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) :
    StringFastShape S s (fastEscapedSource effects s q) := by
  unfold fastEscapedSource
  exact fastEscapedAux_stack (effects := effects) heff q (s.n + 1) s
    (q + 1) 0 0 [] false hinv

private theorem parserFirstSpecialAux_lt : ∀ (bs : List UInt8) (k r : Nat),
    parserFirstSpecialAux k bs = some r -> k ≤ r ∧ r < k + bs.length := by
  intro bs
  induction bs with
  | nil =>
      intro k r h
      simp [parserFirstSpecialAux] at h
  | cons b rest ih =>
      intro k r h
      unfold parserFirstSpecialAux at h
      by_cases hb : parserSpecialByte b = true
      · simp only [if_pos hb] at h
        injection h with hr
        subst hr
        constructor <;> simp
      · simp only [if_neg hb] at h
        have hrec := ih (k + 1) r h
        constructor
        · omega
        · simp only [List.length_cons] at hrec ⊢
          omega

private theorem parserFirstSpecial?_lt {bs : List UInt8} {k : Nat}
    (h : parserFirstSpecial? bs = some k) : k < bs.length := by
  have h' : parserFirstSpecialAux 0 bs = some k := by
    simpa [parserFirstSpecial?] using h
  have hrec := parserFirstSpecialAux_lt bs 0 k h'
  simpa using hrec.2

private theorem findClose_bounds_local {bs : ByteString} {q close : Nat}
    (h : ModelFused.findClose bs q = some close) :
    q + 1 ≤ close ∧ close < bs.size := by
  unfold ModelFused.findClose at h
  have hge := ModelFused.findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1)
    close h
  have hlt := ModelFused.findCloseFrom_lt (bs.drop (q + 1)).toList (q + 1)
    close h
  have hlenList : ((bs.drop (q + 1)).toList).length =
      bs.size - (q + 1) := by
    rw [ByteString.toList_length]
    have hs : (bs.drop (q + 1)).size = (bs.drop (q + 1)).length :=
      (ByteString.length_eq_size _).symm
    rw [hs, ByteString.length_drop, ByteString.length_eq_size]
  rw [hlenList] at hlt
  exact ⟨hge, by omega⟩

private def StringScanShape (S : Singletons) (s : ParserState) (q : Nat) :
    ParserStringScan -> Prop
  | .done t close _special _high =>
      SameStackRootFrames s t ∧ ParserInv S t ∧
      t.doc = s.doc ∧ t.n = s.n ∧
      q + 1 ≤ close ∧ close < s.n
  | .accepted t => StringPushedShape s t
  | .error t _ =>
      t.snk.base.refs.stack = s.snk.base.refs.stack ∧
      t.snk.base.refs.root = s.snk.base.refs.root ∧
      t.snk.base.frames = s.snk.base.frames ∧
      HeapObjPres s t

private theorem parserFailSource_error_shape {S : Singletons} (s : ParserState)
    (q reason offset : Nat) :
    StringScanShape S s q (.error (parserFailSource s reason offset).1
      .refused) := by
  unfold StringScanShape parserFailSource
  dsimp only
  exact ⟨rfl, rfl, rfl, HeapObjPres.of_inv_eq rfl⟩

private theorem parserTailScan_shape {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      ParserInv S s -> q + 1 ≤ j ->
      StringScanShape S s q
        (parserTailScan effects q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hinv hj
      simp only [parserTailScan]
      exact parserFailSource_error_shape s q sinkReasonUnexpectedEnd q
  | succ fuel ih =>
      intro s j special high hinv hj
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge]
        exact parserFailSource_error_shape s q sinkReasonUnexpectedEnd q
      · simp only [if_neg hge]
        have hjlt : j < s.n := by omega
        by_cases hq : parserDocByte s j = 0x22
        · simp only [if_pos hq]
          exact ⟨SameStackRootFrames.refl s, hinv, rfl, rfl, hj, hjlt⟩
        · simp only [if_neg hq]
          by_cases hb : parserDocByte s j = 0x5C
          · simp only [if_pos hb]
            have hfs := fastEscapedSource_stack (effects := effects) heff s q hinv
            cases hf : fastEscapedSource effects s q with
            | accepted s' =>
                simp only [hf] at hfs ⊢
                exact hfs
            | failed s' e =>
                simp only [hf] at hfs ⊢
                rcases hfs with ⟨hInv, hstk, hrt, hfrm, hheap⟩
                exact ⟨hstk, hrt, hfrm, hheap⟩
            | declined _ =>
                simp only [hf] at hfs ⊢
                exact ih s (j + 2) true high hinv (by omega)
          · simp only [if_neg hb]
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20))
              (high || decide (0x80 ≤ (parserDocByte s j).toNat))
              hinv (by omega)

private theorem parserBlockScan_shape {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      ParserInv S s -> q + 1 ≤ i ->
      StringScanShape S s q
        (parserBlockScan effects q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hinv hi
      simp only [parserBlockScan]
      exact parserTailScan_shape (effects := effects) heff q (s.n + 1) s i
        special hvHigh hinv hi
  | succ fuel ih =>
      intro s i special hvHigh hinv hi
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            simp only [hfs]
            exact ih s (i + 32) special hvHigh' hinv (by omega)
        | some k =>
            simp only [hfs]
            have hklt : k < block.length := parserFirstSpecial?_lt hfs
            have hk32 : k < 32 := by simpa [block] using hklt
            have hiat : i + k < s.n := by omega
            have hgeAt : q + 1 ≤ i + k := by omega
            by_cases hq : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hq]
              exact ⟨SameStackRootFrames.refl s, hinv, rfl, rfl, hgeAt, hiat⟩
            · simp only [if_neg hq]
              by_cases hb : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hb]
                have hfs' := fastEscapedSource_stack (effects := effects)
                  heff s q hinv
                cases hf : fastEscapedSource effects s q with
                | accepted s' =>
                    simp only [hf] at hfs' ⊢
                    exact hfs'
                | failed s' e =>
                    simp only [hf] at hfs' ⊢
                    rcases hfs' with ⟨hInv, hstk, hrt, hfrm, hheap⟩
                    exact ⟨hstk, hrt, hfrm, hheap⟩
                | declined _ =>
                    simp only [hf] at hfs' ⊢
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close =>
                        have hbnd := findClose_bounds_local hclose
                        have hclosen : close < s.n := by
                          have hdoc := hinv.docShape
                          omega
                        exact ⟨SameStackRootFrames.refl s, hinv, rfl, rfl, hbnd.1, hclosen⟩
                    | none =>
                        exact parserFailSource_error_shape s q
                          sinkReasonUnexpectedEnd q
              · simp only [if_neg hb]
                cases hclose : ModelFused.findClose s.doc q with
                | some close =>
                    have hbnd := findClose_bounds_local hclose
                    have hclosen : close < s.n := by
                      have hdoc := hinv.docShape
                      omega
                    exact ⟨SameStackRootFrames.refl s, hinv, rfl, rfl, hbnd.1, hclosen⟩
                | none =>
                    exact parserFailSource_error_shape s q
                      sinkReasonUnexpectedEnd q
      · simp only [if_neg hfit]
        exact parserTailScan_shape (effects := effects) heff q (s.n + 1) s i
          special hvHigh hinv hi

private theorem parserStringScanSource_shape {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) :
    StringScanShape S s q (parserStringScanSource effects s q) := by
  unfold parserStringScanSource
  exact parserBlockScan_shape (effects := effects) heff q (s.n + 1) s
    (q + 1) false false hinv (by omega)

private theorem parserBodyBytes_length_local {s : ParserState}
    {bodyStart close : Nat} (hdoc : s.n = s.doc.size)
    (hstart : bodyStart ≤ close) (hclose : close ≤ s.n) :
    (parserBodyBytes s bodyStart close).length = close - bodyStart := by
  unfold parserBodyBytes
  rw [ByteString.toList_length]
  have hs : ((s.doc.drop bodyStart).take (close - bodyStart)).size =
      ((s.doc.drop bodyStart).take (close - bodyStart)).length :=
    (ByteString.length_eq_size _).symm
  rw [hs, ByteString.length_take, ByteString.length_drop]
  have hdoclen : s.doc.length = s.n := by
    rw [ByteString.length_eq_size]
    exact hdoc.symm
  rw [hdoclen]
  exact Nat.min_eq_left (by omega)

private theorem parseStringPlainAfterFind_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s1 : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s1) (hlenBody : len ≤ body.length) :
    StringStackOutcome s1
      (parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainAfterFind
  dsimp only
  by_cases hgate :
      (cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true
  · simp only [if_pos hgate]
    cases hkl : effects.cacheLookup s1 body len with
    | mk opt s2 =>
        have hcl := cacheLookup_facts (effects := effects) heff
          (s := s1) (bytes := body) (len := len) hinv hlenBody
        dsimp only at hcl
        rw [hkl] at hcl
        dsimp only at hcl
        rcases hcl with ⟨hinv2, hsnk2, hmemKey, hheapCL, hsingleCL, htableCL⟩
        have hstk2 : s2.snk.base.refs.stack = s1.snk.base.refs.stack :=
          congrArg (fun st : FusedDomState => st.base.refs.stack) hsnk2
        have hroot2 : s2.snk.base.refs.root = s1.snk.base.refs.root :=
          congrArg (fun st : FusedDomState => st.base.refs.root) hsnk2
        have hfrm2 : s2.snk.base.frames = s1.snk.base.frames :=
          congrArg (fun st : FusedDomState => st.base.frames) hsnk2
        have hsr2 : SameStackRootFrames s1 s2 :=
          ⟨hstk2, hroot2, hfrm2, hsingleCL, htableCL, hheapCL⟩
        try dsimp only
        cases opt with
        | none =>
            try dsimp only
            have hcons := parseStringPlainConstruct_stack (effects := effects)
              heff s2 cacheable cacheKeys high close bodyStart len body
              hinv2 hlenBody
            exact StringStackOutcome.congr_base hsr2 hcons
        | some key =>
            try dsimp only
            have hliveKey : s2.snk.base.refs.inv.heap.live key = true := by
              have hmem := hmemKey key rfl
              have hliveOld := hinv.keyCacheValid.live key hmem
              have hinvEq : s2.snk.base.refs.inv = s1.snk.base.refs.inv :=
                congrArg (fun st : FusedDomState => st.base.refs.inv) hsnk2
              rw [hinvEq]
              exact hliveOld
            cases hpc : effects.pushCached s2 key with
            | mk s3 res =>
                cases res with
                | error f =>
                    try dsimp only
                    have hsh := pushCached_shape (S := S)
                      (effects := effects) heff (s := s2) (s' := s3)
                      (obj := key) (res := .error f) hinv2 hliveKey hpc
                    rcases hsh with ⟨_, hs3eq, hfrm3eq, hheap3⟩
                    rw [hs3eq]
                    exact ⟨hsr2.1, hsr2.2.1, hsr2.2.2.1,
                      HeapFinalPres.of_heapObjPres hsr2.2.2.2.2.2⟩
                | ok u =>
                    cases u
                    try dsimp only
                    have hsh := pushCached_shape (S := S)
                      (effects := effects) heff (s := s2) (s' := s3)
                      (obj := key) (res := .ok ()) hinv2 hliveKey hpc
                    rcases hsh with ⟨hinv3, hstk3, hrt3, hfrm3, hroot3, hheap3⟩
                    have hshape3 : StringPushedShape s2 s3 :=
                      ⟨some key, hroot3, hstk3, hrt3, hfrm3, hheap3⟩
                    have hshape3s1 := StringPushedShape.congr_base hsr2 hshape3
                    by_cases hcache : cacheable = true
                    · simp only [if_pos hcache]
                      have hlive3 := parserInv_rootSlot_live (S := S)
                        hinv3 hroot3
                      have hrk := rememberKey_facts (effects := effects) heff
                        (s := s3) (bytes := body) (len := len) (obj := key)
                        hinv3 hlive3
                      dsimp only at hrk
                      rcases hrk with ⟨hinvR, hsrR, herrR, hownR⟩
                      have hfin := StringPushedShape.of_same_stack_root_frames
                        hshape3s1 hsrR
                      exact StringStackOutcome.ok_i (i' := close + 1) hfin
                    · simp only [if_neg hcache]
                      exact StringStackOutcome.ok_i (i' := close + 1) hshape3s1
  · simp only [if_neg hgate]
    exact parseStringPlainConstruct_stack (effects := effects) heff s1
      cacheable cacheKeys high close bodyStart len body hinv hlenBody

private theorem parseStringPlainSource_stack {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s0 : ParserState) (cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s0) (hlenBody : len ≤ body.length) :
    StringStackOutcome s0
      (parseStringPlainSource effects s0 cacheKeys high close bodyStart len
        body) := by
  unfold parseStringPlainSource
  dsimp only
  by_cases hck : cacheKeys = true
  · simp only [if_pos hck]
    by_cases husable :
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0) = true
    · rw [if_pos husable]
      cases hfk : FusedFindKeyDenotes s0.snk.base body len with
      | mk opt bstate =>
          try dsimp only
          generalize hs1 :
              ({ s0 with snk := { s0.snk with base := bstate } } : ParserState) = s1
          have hfkSnd : bstate =
              (FusedFindKeyDenotes s0.snk.base body len).2 :=
            (congrArg Prod.snd hfk).symm
          have hfkFst : opt =
              (FusedFindKeyDenotes s0.snk.base body len).1 :=
            (congrArg Prod.fst hfk).symm
          have hsEq : s1 =
              { s0 with snk := { s0.snk with base :=
                (FusedFindKeyDenotes s0.snk.base body len).2 } } := by
            rw [<- hs1]
            exact congrArg (fun b => ({ s0 with snk :=
              { s0.snk with base := b } } : ParserState)) hfkSnd
          have hf := fusedFindKey_parserInv (S := S) (s := s0)
            hinv body len
          dsimp only at hf
          rcases hf with ⟨hinv1Exp, hsr1Exp, hliveExp⟩
          have hinv1 : ParserInv S s1 := by
            simpa [hsEq] using hinv1Exp
          have hsr1 : SameStackRootFrames s0 s1 := by
            simpa [hsEq] using hsr1Exp
          have hliveOpt : ∀ key : ObjId, opt = some key ->
              s1.snk.base.refs.inv.heap.live key = true := by
            intro key hkey
            have hkey' :
                (FusedFindKeyDenotes s0.snk.base body len).1 = some key := by
              rw [<- hfkFst]
              exact hkey
            have hl := hliveExp key hkey'
            simpa [hsEq] using hl
          cases opt with
          | some key =>
              try dsimp only
              cases hpc : effects.pushCached s1 key with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      try dsimp only
                      have hliveKey := hliveOpt key rfl
                      have hsh := pushCached_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (obj := key) (res := .error f) hinv1 hliveKey hpc
                      rcases hsh with ⟨_, hs2eq, hfrm2eq, hheap2⟩
                      rw [hs2eq]
                      exact ⟨hsr1.1, hsr1.2.1, hsr1.2.2.1,
                        HeapFinalPres.of_heapObjPres hsr1.2.2.2.2.2⟩
                  | ok u =>
                      cases u
                      try dsimp only
                      have hliveKey := hliveOpt key rfl
                      have hsh := pushCached_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (obj := key) (res := .ok ()) hinv1 hliveKey hpc
                      rcases hsh with ⟨hinv2, hstk2, hrt2, hfrm2, hroot2, hheap2⟩
                      have hshape2 : StringPushedShape s1 s2 :=
                        ⟨some key, hroot2, hstk2, hrt2, hfrm2, hheap2⟩
                      have hshape0 := StringPushedShape.congr_base hsr1 hshape2
                      exact StringStackOutcome.ok_i (i' := close + 1) hshape0
          | none =>
              try dsimp only
              have haf := parseStringPlainAfterFind_stack (effects := effects)
                heff s1 (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
                cacheKeys high close bodyStart len body hinv1 hlenBody
              exact StringStackOutcome.congr_base hsr1 haf
    · rw [if_neg husable]
      exact parseStringPlainAfterFind_stack (effects := effects) heff s0
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
        cacheKeys high close bodyStart len body hinv hlenBody
  · have hcond :
        ¬((if cacheKeys = true then
              decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
            else false) = true) := by
      simp [hck]
    rw [if_neg hcond]
    exact parseStringPlainAfterFind_stack (effects := effects) heff s0
      (if cacheKeys = true then
        decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
      else false)
      cacheKeys high close bodyStart len body hinv hlenBody

/-- Companion stack/root/frame and heap shape of `Parser.parseString` source
results: an accepted string leaves the receiver stack/root either at the
pushed slot (empty-frame root write) or as the earlier stack appended with that
slot, with the slot-dependent frames and eviction-aware heap preservation; a
refusal leaves the receiver stack/root/frames unchanged with the same heap
preservation. -/
theorem parseStringSource_stack_shape {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} (hinv : ParserInv S s) (cacheKeys : Bool) :
    match parseStringSource effects s cacheKeys with
    | .ok t =>
        ∃ slot, ParserRootSlot t.snk slot ∧
        t.snk.base.refs.stack =
          (if s.snk.base.frames = [] then s.snk.base.refs.stack
           else s.snk.base.refs.stack ++ [slot]) ∧
        t.snk.base.refs.root =
          (if s.snk.base.frames = [] then slot else s.snk.base.refs.root) ∧
        t.snk.base.frames =
          (match slot with
           | some _ => s.snk.base.frames
           | none => markLastFailed s.snk.base.frames) ∧
        HeapFinalPres s t
    | .error t _ =>
        t.snk.base.refs.stack = s.snk.base.refs.stack ∧
        t.snk.base.refs.root = s.snk.base.refs.root ∧
        t.snk.base.frames = s.snk.base.frames ∧
        HeapFinalPres s t
    | .outOfFuel t => False := by
  unfold parseStringSource
  dsimp only
  have hscan := parserStringScanSource_shape (effects := effects) heff s s.i hinv
  cases hs : parserStringScanSource effects s s.i with
  | accepted s' =>
      simp only [hs] at hscan ⊢
      have hshape : StringPushedShape s s' := by
        simpa [StringScanShape] using hscan
      exact hshape.toFinal
  | error s' e =>
      simp only [hs] at hscan ⊢
      have herr : s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
          s'.snk.base.refs.root = s.snk.base.refs.root ∧
          s'.snk.base.frames = s.snk.base.frames ∧ HeapObjPres s s' := by
        simpa [StringScanShape] using hscan
      rcases herr with ⟨hstk, hrt, hfrm, hheap⟩
      exact ⟨hstk, hrt, hfrm, HeapFinalPres.of_heapObjPres hheap⟩
  | done s0 close special high =>
      simp only [hs] at hscan ⊢
      rcases hscan with ⟨hsrDone, hinv0, hdocEq, hnEq, hstart, hcloseScan⟩
      by_cases hspec : ¬ special
      · rw [if_pos hspec]
        have hclosele : close ≤ s0.n := by
          have h0n : s0.n = s.n := hnEq
          omega
        have hbodyLen := parserBodyBytes_length_local (s := s0)
          (bodyStart := s.i + 1) (close := close)
          hinv0.docShape hstart hclosele
        have hlenBody : close - (s.i + 1) ≤
            (parserBodyBytes s0 (s.i + 1) close).length :=
          Eq.mp (congrArg (fun n => close - (s.i + 1) ≤ n) hbodyLen.symm)
            (Nat.le_refl _)
        have hplain := parseStringPlainSource_stack (effects := effects) heff
          s0 cacheKeys high close (s.i + 1) (close - (s.i + 1))
          (parserBodyBytes s0 (s.i + 1) close) hinv0 hlenBody
        exact StringStackOutcome.congr_base hsrDone hplain
      · rw [if_neg hspec]
        have hclosele : close ≤ s0.n := by
          have h0n : s0.n = s.n := hnEq
          omega
        have hstg := parseEscapedStagedSource_stack (effects := effects) heff
          s0 s.i (s.i + 1) close hinv0 hclosele
        exact StringStackOutcome.congr_base hsrDone hstg

/-! ## Pending-preservation companions -/

private theorem ParserStringReceiverFrame.pending_eq {s s' : ParserState}
    (h : ParserStringReceiverFrame s s') :
    s'.snk.base.pending = s.snk.base.pending := by
  unfold ParserStringReceiverFrame at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hpend, _⟩
  exact hpend

private theorem newAscii_ok_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newAscii s bytes = .ok (s', o)) :
    s'.snk.base.pending = s.snk.base.pending := by
  have hok := heff.newAscii_ok hinv h
  unfold ParserNewAsciiStringOk at hok
  rcases hok with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound,
    hcell, hms, himg, hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  exact ParserStringReceiverFrame.pending_eq hrecv

private theorem newUnicodeKnown_ok_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeKnown s bytes nchars maxchar = .ok (s', o)) :
    s'.snk.base.pending = s.snk.base.pending := by
  have hok := heff.newUnicodeKnown_ok hinv h
  unfold ParserNewUnicodeKnownOk at hok
  rcases hok with ⟨r, out, st, cs, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, himg, h14, h15, h16, h17, h18, h19, h20, hrecv⟩
  exact ParserStringReceiverFrame.pending_eq hrecv

private theorem newUnicodeFromCodes_ok_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {codes : List Nat} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeFromCodes s codes nchars maxchar =
      .ok (s', o)) :
    s'.snk.base.pending = s.snk.base.pending := by
  have hok := heff.newUnicodeFromCodes_ok hinv h
  unfold ParserNewUnicodeFromCodesOk at hok
  rcases hok with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, himg, h17, h18, h19,
    h20, h21, h22, h23, hrecv⟩
  exact ParserStringReceiverFrame.pending_eq hrecv

private theorem pushBuilt_ok_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {o : ObjId}
    (hinv : ParserInv S s)
    (hpre : o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤
        s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids)
    (h : effects.pushBuilt s (.ok o) = (s', .ok ())) :
    s'.snk.base.pending = s.snk.base.pending := by
  have hpre' : ∀ o', (Except.ok o : Except Fail ObjId) = .ok o' →
      o' ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o' + 1 ≤
        s.snk.base.refs.inv.owned.occurs o' ∧
      o' ∉ s.keyCache.ids := by
    intro o' ho'
    injection ho' with hEq
    subst hEq
    exact hpre
  have hs := heff.pushBuilt_spec hinv hpre' h
  obtain ⟨_, _, _, _, _, _, _, _, _, hOk, _, _, _, _, _, _⟩ := hs
  exact (hOk o rfl rfl).1

private theorem pushBuilt_errorBuilt_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {f : Fail}
    (hinv : ParserInv S s)
    (h : effects.pushBuilt s (.error f) = (s', .ok ())) :
    s'.snk.base.pending ≠ none := by
  have hpre' : ∀ o', (Except.error f : Except Fail ObjId) = .ok o' →
      o' ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o' + 1 ≤
        s.snk.base.refs.inv.owned.occurs o' ∧
      o' ∉ s.keyCache.ids := by
    intro o' ho'
    cases ho'
  have hs := heff.pushBuilt_spec hinv hpre' h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hErrBuilt, _, _, _, _, _⟩ := hs
  exact (hErrBuilt f rfl rfl).1

private theorem pushCached_ok_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {obj : ObjId}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (h : effects.pushCached s obj = (s', .ok ())) :
    s'.snk.base.pending = s.snk.base.pending := by
  have hs := heff.pushCached_spec hinv hlive h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hOk, _, _⟩ := hs
  exact (hOk rfl).1

private theorem rememberKey_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    (effects.rememberKey s bytes len obj).snk.base.pending =
      s.snk.base.pending := by
  have hs := heff.rememberKey_spec s bytes len obj hinv hlive
  dsimp only at hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpend, _, _, _⟩ := hs
  exact hpend

private theorem cacheLookup_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat}
    (hinv : ParserInv S s) (hlen : len ≤ bytes.length) :
    (effects.cacheLookup s bytes len).2.snk.base.pending =
      s.snk.base.pending := by
  have hs := heff.cacheLookup_spec hinv hlen
  dsimp only at hs
  obtain ⟨_, _, _, _, _, _, _, hsnk, _, _, _, _, _, _, _⟩ := hs
  exact congrArg (fun st : FusedDomState => st.base.pending) hsnk

private theorem cacheStore_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hinv : ParserInv S s) (hlen : len ≤ bytes.length)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (herrObj : obj ∉ s.snk.base.refs.inv.errRefs) :
    (effects.cacheStore s bytes len obj).snk.base.pending =
      s.snk.base.pending := by
  have hs := heff.cacheStore_spec (s := s) (bytes := bytes) (len := len)
    (obj := obj) hinv hlen hlive herrObj
  dsimp only at hs
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpend, _⟩ := hs
  exact hpend

private theorem FusedFindKeyDenotes_pending_local (st : FusedBuilderState)
    (bytes : List UInt8) (len : Nat) :
    (FusedFindKeyDenotes st bytes len).2.pending = st.pending := by
  unfold FusedFindKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
  · rw [if_neg hgate]
    cases hkc : st.keyCache with
    | none => rfl
    | some kc =>
        dsimp only
        by_cases hd : kc.disabled
        · simp [hd]
        · simp [hd, FusedSetKeyCache]

private def StringOkPending (s : ParserState) :
    ScanOutcome ParserState → Prop
  | .ok t => s.snk.base.pending ≠ none → t.snk.base.pending ≠ none
  | .error _ _ => True
  | .outOfFuel _ => True

private theorem StringOkPending.congr_base_pending {s s' : ParserState}
    (hpend : s'.snk.base.pending = s.snk.base.pending)
    {r : ScanOutcome ParserState} (h : StringOkPending s' r) :
    StringOkPending s r := by
  cases r with
  | ok t =>
      simp only [StringOkPending] at h ⊢
      intro hp
      apply h
      rw [hpend]
      exact hp
  | error t e =>
      simp only [StringOkPending] at h ⊢
  | outOfFuel t =>
      simp only [StringOkPending] at h ⊢

private def FastEscapedPending (s : ParserState) :
    FastEscapedResult → Prop
  | .accepted t => s.snk.base.pending ≠ none → t.snk.base.pending ≠ none
  | _ => True

private theorem fastEscapedAux_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (codes : List Nat) (rawHigh : Bool),
      ParserInv S s ->
      FastEscapedPending s
        (fastEscapedAux effects q fuel s i o maxchar codes rawHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar codes rawHigh hinv
      simp only [fastEscapedAux]
      simp only [FastEscapedPending]
  | succ fuel ih =>
      intro s i o maxchar codes rawHigh hinv
      simp only [fastEscapedAux]
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge]
        simp only [FastEscapedPending]
      · simp only [if_neg hge]
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc]
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc]
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb]
                      simp only [FastEscapedPending]
                  | ok u =>
                      cases u
                      simp only [hpb]
                      simp only [FastEscapedPending]
                      intro _
                      have hpend := pushBuilt_errorBuilt_pending (S := S)
                        (effects := effects) heff (s := s) (s' := s2)
                        (f := f) hinv hpb
                      simpa using hpend
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc]
              obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
                newUnicodeFromCodes_ok_facts (effects := effects) heff
                  (s := s) (s' := s1) hinv hnc
              have hp1 := newUnicodeFromCodes_ok_pending (effects := effects)
                heff (s := s) (s' := s1) hinv hnc
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      simp only [hpb]
                      simp only [FastEscapedPending]
                  | ok u =>
                      cases u
                      simp only [hpb]
                      simp only [FastEscapedPending]
                      intro hp
                      have hp2 := pushBuilt_ok_pending (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (o := obj) hinv1 hpre1 hpb
                      simpa [hp2, hp1] using hp
        · simp only [if_neg hc]
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl]
            simp only [FastEscapedPending]
          · simp only [if_neg hctrl]
            by_cases hne : parserDocByte s i ≠ 0x5C
            · simp only [if_pos hne]
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii]
                by_cases ho : o ≥ 64
                · simp only [if_pos ho]
                  simp only [FastEscapedPending]
                · simp only [if_neg ho]
                  exact ih s (i + 1) (o + 1) maxchar
                    (codes ++ [(parserDocByte s i).toNat]) rawHigh hinv
              · simp only [if_neg hascii]
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu]
                    simp only [FastEscapedPending]
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      simp only [FastEscapedPending]
                    · simp only [if_neg hnc]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        simp only [FastEscapedPending]
                      · simp only [if_neg ho]
                        exact ih s (i + k) (o + 1) (Nat.max maxchar cp)
                          (codes ++ [cp]) true hinv
            · simp only [if_neg hne]
              try dsimp only
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1]
                simp only [FastEscapedPending]
              · simp only [if_neg hi1]
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue]
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4]
                    simp only [FastEscapedPending]
                  · simp only [if_neg h4]
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx]
                        simp only [FastEscapedPending]
                    | some hi =>
                        simp only [hhx]
                        try dsimp only
                        change FastEscapedPending s
                          (match
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                           | none => .declined s
                           | some (cp, next) =>
                               if IsNoncharacter cp then .declined s
                               else if o ≥ 64 then .declined s
                               else
                                 fastEscapedAux effects q fuel s next (o + 1)
                                   (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                   (codes ++ [cp]) rawHigh)
                        cases hres_val :
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                        | none =>
                            simp only [hres_val]
                            simp only [FastEscapedPending]
                        | some p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hres_val]
                            by_cases hnc : IsNoncharacter cp = true
                            · simp only [if_pos hnc]
                              simp only [FastEscapedPending]
                            · simp only [if_neg hnc]
                              by_cases ho : o ≥ 64
                              · simp only [if_pos ho]
                                simp only [FastEscapedPending]
                              · simp only [if_neg ho]
                                exact ih s next (o + 1)
                                  (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                  (codes ++ [cp]) rawHigh hinv
                · simp only [if_neg hue]
                  try dsimp only
                  generalize hcp_def :
                      (if parserDocByte s (i + 1) = 0x22 then some 0x22
                       else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                       else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                       else if parserDocByte s (i + 1) = 0x62 then some 0x08
                       else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                       else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                       else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                       else if parserDocByte s (i + 1) = 0x74 then some 0x09
                       else none) = cpOpt
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val]
                      simp only [FastEscapedPending]
                  | some cp =>
                      simp only [hcp_val]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        simp only [FastEscapedPending]
                      · simp only [if_neg ho]
                        exact ih s (i + 1 + 1) (o + 1)
                          (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                          (codes ++ [cp]) rawHigh hinv

private theorem fastEscapedSource_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) :
    FastEscapedPending s (fastEscapedSource effects s q) := by
  unfold fastEscapedSource
  exact fastEscapedAux_pending (effects := effects) heff q (s.n + 1) s
    (q + 1) 0 0 [] false hinv

private def ParserStringScanPending (s : ParserState) :
    ParserStringScan → Prop
  | .done t _ _ _ => t.snk.base.pending = s.snk.base.pending
  | .accepted t => s.snk.base.pending ≠ none → t.snk.base.pending ≠ none
  | .error _ _ => True

private theorem parserTailScan_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      ParserInv S s ->
      ParserStringScanPending s
        (parserTailScan effects q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hinv
      simp only [parserTailScan]
      simp only [ParserStringScanPending]
  | succ fuel ih =>
      intro s j special high hinv
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge]
        simp only [ParserStringScanPending]
      · simp only [if_neg hge]
        by_cases hq : parserDocByte s j = 0x22
        · simp only [if_pos hq]
          simp only [ParserStringScanPending]
        · simp only [if_neg hq]
          by_cases hb : parserDocByte s j = 0x5C
          · simp only [if_pos hb]
            have hfs := fastEscapedSource_pending (effects := effects) heff
              s q hinv
            cases hf : fastEscapedSource effects s q with
            | accepted s' =>
                simp only [hf] at hfs ⊢
                simpa [FastEscapedPending, ParserStringScanPending] using hfs
            | failed s' e =>
                simp only [hf]
                simp only [ParserStringScanPending]
            | declined _ =>
                simp only [hf]
                exact ih s (j + 2) true high hinv
          · simp only [if_neg hb]
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20))
              (high || decide (0x80 ≤ (parserDocByte s j).toNat))
              hinv

private theorem parserBlockScan_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      ParserInv S s ->
      ParserStringScanPending s
        (parserBlockScan effects q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hinv
      simp only [parserBlockScan]
      exact parserTailScan_pending (effects := effects) heff q (s.n + 1)
        s i special hvHigh hinv
  | succ fuel ih =>
      intro s i special hvHigh hinv
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            simp only [hfs]
            exact ih s (i + 32) special hvHigh' hinv
        | some k =>
            simp only [hfs]
            by_cases hq : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hq]
              simp only [ParserStringScanPending]
            · simp only [if_neg hq]
              by_cases hb : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hb]
                have hfs' := fastEscapedSource_pending (effects := effects)
                  heff s q hinv
                cases hf : fastEscapedSource effects s q with
                | accepted s' =>
                    simp only [hf] at hfs' ⊢
                    simpa [FastEscapedPending, ParserStringScanPending] using hfs'
                | failed s' e =>
                    simp only [hf]
                    simp only [ParserStringScanPending]
                | declined _ =>
                    simp only [hf]
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close =>
                        simp only [hclose]
                        simp only [ParserStringScanPending]
                    | none =>
                        simp only [hclose]
                        simp only [ParserStringScanPending]
              · simp only [if_neg hb]
                cases hclose : ModelFused.findClose s.doc q with
                | some close =>
                    simp only [hclose]
                    simp only [ParserStringScanPending]
                | none =>
                    simp only [hclose]
                    simp only [ParserStringScanPending]
      · simp only [if_neg hfit]
        exact parserTailScan_pending (effects := effects) heff q (s.n + 1)
          s i special hvHigh hinv

private theorem parserStringScanSource_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) :
    ParserStringScanPending s (parserStringScanSource effects s q) := by
  unfold parserStringScanSource
  exact parserBlockScan_pending (effects := effects) heff q (s.n + 1) s
    (q + 1) false false hinv

private theorem parseStringHighSource_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (bodyStart close : Nat) (cacheKeys : Bool)
    (hinv : ParserInv S s) :
    StringOkPending s
      (parseStringHighSource effects s bodyStart close cacheKeys) := by
  unfold parseStringHighSource
  dsimp only
  let s1 : ParserState := { s with sawHigh := true }
  have hinv1 : ParserInv S s1 := parserInv_set_sawHigh hinv
  have hp1 : s1.snk.base.pending = s.snk.base.pending := rfl
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      simp only [StringOkPending]
  | some cs =>
      dsimp only
      cases hnon : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          simp only [StringOkPending]
      | none =>
          dsimp only
          let body := parserBodyBytes s1 bodyStart close
          let len := close - bodyStart
          cases hnew : effects.newUnicodeKnown s1 body cs.length
              (parserMaxCodePoint cs) with
          | error f =>
              dsimp only
              cases hpb : effects.pushBuilt s1 (.error f) with
              | mk s2 r2 =>
                  cases r2 with
                  | error f2 =>
                      dsimp only
                      simp only [StringOkPending]
                  | ok u =>
                      cases u
                      dsimp only
                      simp only [StringOkPending]
                      intro _
                      exact pushBuilt_errorBuilt_pending (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (f := f) hinv1 hpb
          | ok pair =>
              obtain ⟨s2, obj⟩ := pair
              dsimp only
              obtain ⟨hinv2, hsr2, hpre2, hfresh2⟩ :=
                newUnicodeKnown_ok_facts (effects := effects) heff (s := s1)
                  (s' := s2) hinv1 hnew
              have hp2 : s2.snk.base.pending = s1.snk.base.pending :=
                newUnicodeKnown_ok_pending (effects := effects) heff
                  (s := s1) (s' := s2) hinv1 hnew
              cases hpb : effects.pushBuilt s2 (.ok obj) with
              | mk s3 r3 =>
                  cases r3 with
                  | error f2 =>
                      dsimp only
                      simp only [StringOkPending]
                  | ok u =>
                      cases u
                      dsimp only
                      have hsh := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := s2) (s' := s3)
                        (o := obj) (r := .ok ()) hinv2 hpre2 hpb
                      rcases hsh with ⟨hinv3, hstk3, hrt3, hfrm3, hroot3,
                        herr3, hheap3, hown3⟩
                      have hp3 : s3.snk.base.pending = s2.snk.base.pending :=
                        pushBuilt_ok_pending (S := S) (effects := effects)
                          heff (s := s2) (s' := s3) (o := obj) hinv2 hpre2 hpb
                      by_cases hck : cacheKeys = true
                      · rw [if_pos hck]
                        by_cases hgate :
                            (decide (close - bodyStart ≤ keyCacheMaxKey) &&
                              parserCacheUsable s3) = true
                        · rw [if_pos hgate]
                          have hlive3 : s3.snk.base.refs.inv.heap.live obj = true :=
                            parserInv_rootSlot_live (S := S) hinv3 hroot3
                          have hpR :
                              (effects.rememberKey s3 body len obj).snk.base.pending =
                                s3.snk.base.pending :=
                            rememberKey_pending (effects := effects) heff
                              (s := s3) (bytes := body) (len := len)
                              (obj := obj) hinv3 hlive3
                          simp only [StringOkPending]
                          intro hp
                          rw [hpR, hp3, hp2, hp1]
                          exact hp
                        · rw [if_neg hgate]
                          simp only [StringOkPending]
                          intro hp
                          rw [hp3, hp2, hp1]
                          exact hp
                      · rw [if_neg hck]
                        simp only [StringOkPending]
                        intro hp
                        rw [hp3, hp2, hp1]
                        exact hp

private theorem parseStringPlainConstruct_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s) (hlenBody : len ≤ body.length) :
    StringOkPending s
      (parseStringPlainConstruct effects s cacheable cacheKeys high
        close bodyStart len body) := by
  unfold parseStringPlainConstruct
  by_cases hh : high = true
  · rw [if_pos hh]
    have hsrc := parseStringHighSource_pending (effects := effects) heff
      s bodyStart close cacheKeys hinv
    cases hres : parseStringHighSource effects s bodyStart close cacheKeys with
    | ok t =>
        simp only [hres] at hsrc ⊢
        simp only [StringOkPending] at hsrc ⊢
        exact hsrc
    | error t e =>
        simp only [hres]
        simp only [StringOkPending]
    | outOfFuel t =>
        simp only [hres]
        simp only [StringOkPending]
  · rw [if_neg hh]
    cases hnew : effects.newAscii s body with
    | error f =>
        dsimp only
        cases hpb : effects.pushBuilt s (.error f) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                simp only [StringOkPending]
            | ok u =>
                cases u
                dsimp only
                simp only [StringOkPending]
                intro _
                exact pushBuilt_errorBuilt_pending (S := S)
                  (effects := effects) heff (s := s) (s' := s2)
                  (f := f) hinv hpb
    | ok pair =>
        obtain ⟨s1, obj⟩ := pair
        dsimp only
        obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
          newAscii_ok_facts (effects := effects) heff (s := s)
            (s' := s1) hinv hnew
        have hp1 : s1.snk.base.pending = s.snk.base.pending :=
          newAscii_ok_pending (effects := effects) heff (s := s)
            (s' := s1) hinv hnew
        cases hpb : effects.pushBuilt s1 (.ok obj) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                simp only [StringOkPending]
            | ok u =>
                cases u
                dsimp only
                have hsh := pushBuilt_ok_shape (S := S)
                  (effects := effects) heff (s := s1) (s' := s2)
                  (o := obj) (r := .ok ()) hinv1 hpre1 hpb
                rcases hsh with ⟨hinv2, hstk2, hrt2, hfrm2, hroot2, herr2,
                  hheap2, hown2⟩
                have hp2 : s2.snk.base.pending = s1.snk.base.pending :=
                  pushBuilt_ok_pending (S := S) (effects := effects) heff
                    (s := s1) (s' := s2) (o := obj) hinv1 hpre1 hpb
                by_cases hck : cacheKeys = true
                · rw [if_pos hck]
                  by_cases hcacheable : cacheable = true
                  · rw [if_pos hcacheable]
                    have hlive2 : s2.snk.base.refs.inv.heap.live obj = true :=
                      parserInv_rootSlot_live (S := S) hinv2 hroot2
                    have hrk := rememberKey_facts (effects := effects) heff
                      (s := s2) (bytes := body) (len := len) (obj := obj)
                      hinv2 hlive2
                    dsimp only at hrk
                    rcases hrk with ⟨hinvRK, hsrRK, herrRK, hownRK⟩
                    have hpRK :
                        (effects.rememberKey s2 body len obj).snk.base.pending =
                          s2.snk.base.pending :=
                      rememberKey_pending (effects := effects) heff
                        (s := s2) (bytes := body) (len := len) (obj := obj)
                        hinv2 hlive2
                    have hrootRK : ParserRootSlot
                        (effects.rememberKey s2 body len obj).snk
                        (some obj) :=
                      ParserRootSlot.congr_stack_root_frames hsrRK hroot2
                    have hliveRK :
                        (effects.rememberKey s2 body len obj).snk.base.refs.inv.heap.live obj = true :=
                      parserInv_rootSlot_live (S := S) hinvRK hrootRK
                    have herrObjRK : obj ∉
                        (effects.rememberKey s2 body len obj).snk.base.refs.inv.errRefs := by
                      rw [herrRK]
                      exact herr2
                    by_cases hlenk : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenk]
                      have hpCT :
                          (effects.cacheStore
                              (effects.rememberKey s2 body len obj)
                              body len obj).snk.base.pending =
                            (effects.rememberKey s2 body len obj).snk.base.pending :=
                        cacheStore_pending (effects := effects) heff
                          (s := effects.rememberKey s2 body len obj)
                          (bytes := body) (len := len) (obj := obj)
                          hinvRK hlenBody hliveRK herrObjRK
                      simp only [StringOkPending]
                      intro hp
                      simpa [hpCT, hpRK, hp2, hp1] using hp
                    · rw [if_neg hlenk]
                      simp only [StringOkPending]
                      intro hp
                      simpa [hpRK, hp2, hp1] using hp
                  · rw [if_neg hcacheable]
                    by_cases hlenk : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenk]
                      have hlive2 : s2.snk.base.refs.inv.heap.live obj = true :=
                        parserInv_rootSlot_live (S := S) hinv2 hroot2
                      have hpCT :
                          (effects.cacheStore s2 body len obj).snk.base.pending =
                            s2.snk.base.pending :=
                        cacheStore_pending (effects := effects) heff
                          (s := s2) (bytes := body) (len := len)
                          (obj := obj) hinv2 hlenBody hlive2 herr2
                      simp only [StringOkPending]
                      intro hp
                      simpa [hpCT, hp2, hp1] using hp
                    · rw [if_neg hlenk]
                      simp only [StringOkPending]
                      intro hp
                      simpa [hp2, hp1] using hp
                · rw [if_neg hck]
                  simp only [StringOkPending]
                  intro hp
                  simpa [hp2, hp1] using hp

private theorem stagedFinish_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (codes : List Nat) (o maxchar close : Nat)
    (hinv : ParserInv S s) :
    StringOkPending s (stagedFinish effects s codes o maxchar close) := by
  unfold stagedFinish
  cases hnew : effects.newUnicodeFromCodes s codes o maxchar with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt s (.error f) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 =>
              dsimp only
              simp only [StringOkPending]
          | ok u =>
              cases u
              dsimp only
              simp only [StringOkPending]
              intro _
              exact pushBuilt_errorBuilt_pending (S := S)
                (effects := effects) heff (s := s) (s' := s2)
                (f := f) hinv hpb
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      dsimp only
      obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
        newUnicodeFromCodes_ok_facts (effects := effects) heff
          (s := s) (s' := s1) hinv hnew
      have hp1 := newUnicodeFromCodes_ok_pending (effects := effects)
        heff (s := s) (s' := s1) hinv hnew
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 =>
              dsimp only
              simp only [StringOkPending]
          | ok u =>
              cases u
              dsimp only
              have hp2 := pushBuilt_ok_pending (S := S)
                (effects := effects) heff (s := s1) (s' := s2)
                (o := obj) hinv1 hpre1 hpb
              simp only [StringOkPending]
              intro hp
              simpa [hp2, hp1] using hp

private theorem stagedDecodeAux_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (q bodyStart close : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat),
      ParserInv S s -> close ≤ s.n -> close - i < fuel ->
      StringOkPending s
        (stagedDecodeAux effects q bodyStart close fuel s i o maxchar
          rawHigh codes) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes hinv hclose hfuel
      simp only [stagedDecodeAux]
      simp only [StringOkPending]
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes hinv hclose hfuel
      simp only [stagedDecodeAux]
      by_cases hge : i ≥ close
      · simp only [if_pos hge]
        by_cases hrh : rawHigh = true
        · simp only [if_pos hrh]
          cases hnon : ModelFused.bodyNonchar
              ({ s with sawHigh := true } : ParserState).doc bodyStart close with
          | some k =>
              dsimp only
              simp [StringOkPending, parserFailOutcome]
          | none =>
              simp only [hnon]
              have hinvS : ParserInv S { s with sawHigh := true } :=
                parserInv_set_sawHigh (S := S) hinv
              have hfin := stagedFinish_pending (effects := effects) heff
                { s with sawHigh := true } codes o maxchar close hinvS
              exact StringOkPending.congr_base_pending
                (s := s) (s' := { s with sawHigh := true }) rfl hfin
        · simp only [if_neg hrh]
          exact stagedFinish_pending (effects := effects) heff s codes o maxchar
            close hinv
      · simp only [if_neg hge]
        by_cases hctrl : parserDocByte s i < 0x20
        · simp only [if_pos hctrl]
          simp [StringOkPending, parserFailOutcome]
        · simp only [if_neg hctrl]
          by_cases hbs : parserDocByte s i ≠ 0x5C
          · simp only [if_pos hbs]
            by_cases hascii : parserDocByte s i < 0x80
            · simp only [if_pos hascii]
              have hfuel' : close - (i + 1) < fuel := by omega
              exact ih s (i + 1) (o + 1)
                (Nat.max maxchar (parserDocByte s i).toNat) rawHigh
                (codes ++ [(parserDocByte s i).toNat]) hinv hclose hfuel'
            · simp only [if_neg hascii]
              cases hu : ModelFused.utf8Step s.doc i close with
              | none =>
                  simp only [hu]
                  simp [StringOkPending, parserFailOutcome]
              | some pk =>
                  obtain ⟨cp, k⟩ := pk
                  simp only [hu]
                  have hk : k ≠ 0 := (ModelFused.utf8Step_forward hu).2.1
                  have hfuel' : close - (i + k) < fuel := by omega
                  exact ih s (i + k) (o + 1) (Nat.max maxchar cp) true
                    (codes ++ [cp]) hinv hclose hfuel'
          · simp only [if_neg hbs]
            try dsimp only
            by_cases hi1 : i + 1 ≥ s.n
            · simp only [if_pos hi1]
              simp [StringOkPending, parserFailOutcome]
            · simp only [if_neg hi1]
              by_cases hue : parserDocByte s (i + 1) = 0x75
              · simp only [if_pos hue]
                cases hesc : parserStagedUnicodeEscape s q i (i + 1) with
                | error err =>
                    simp only [hesc]
                    obtain ⟨reason, off⟩ := err
                    simp [StringOkPending, parserFailOutcome]
                | ok pc =>
                    obtain ⟨cp, next⟩ := pc
                    simp only [hesc]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      simp [StringOkPending, parserFailOutcome]
                    · simp only [if_neg hnc]
                      have hnext := parserStagedUnicodeEscape_next hesc
                      have hfuel' : close - next < fuel := by omega
                      exact ih s next (o + 1) (Nat.max maxchar cp) rawHigh
                        (codes ++ [cp]) hinv hclose hfuel'
              · simp only [if_neg hue]
                try dsimp only
                generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt
                cases hcp_val : cpOpt with
                | none =>
                    simp only [hcp_val]
                    simp [StringOkPending, parserFailOutcome]
                | some cp =>
                    simp only [hcp_val]
                    have hfuel' : close - (i + 1 + 1) < fuel := by omega
                    exact ih s (i + 1 + 1) (o + 1) (Nat.max maxchar cp)
                      rawHigh (codes ++ [cp]) hinv hclose hfuel'

private theorem parseEscapedStagedSource_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q bodyStart close : Nat)
    (hinv : ParserInv S s) (hclose : close ≤ s.n) :
    StringOkPending s
      (parseEscapedStagedSource effects s q bodyStart close) := by
  unfold parseEscapedStagedSource
  dsimp only
  by_cases hsmall : close - bodyStart + 1 ≤ 64
  · simp only [if_pos hsmall]
    have hfuel : close - bodyStart < s.n + 1 := by omega
    exact stagedDecodeAux_pending (effects := effects) heff q bodyStart close
      (s.n + 1) s bodyStart 0 0 false [] hinv hclose hfuel
  · simp only [if_neg hsmall]
    cases hcb : codeBufSource effects.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len' scratch' mem' =>
        dsimp only
        have hA := heff.alloc_admissible
        have hcbi := codeBufSource_parserInv (S := S) (A := effects.A)
          hA (s := s) hinv hcb
        dsimp only at hcbi
        rcases hcbi with ⟨hinv1, -, -, -⟩
        let s1 : ParserState :=
          { s with mem := mem',
                   snk := { s.snk with base :=
                     { s.snk.base with scratch := scratch' } } }
        have hclose1 : close ≤ s1.n := hclose
        have hfuel : close - bodyStart < s.n + 1 := by omega
        exact StringOkPending.congr_base_pending
          (s := s) (s' := s1) rfl
          (stagedDecodeAux_pending (effects := effects) heff q bodyStart close
            (s.n + 1) s1 bodyStart 0 0 false [] hinv1 hclose1 hfuel)
    | fail mem' =>
        dsimp only
        simp [StringOkPending]
    | alignmentFault =>
        dsimp only
        simp [StringOkPending]
    | overflow =>
        dsimp only
        simp [StringOkPending]

private theorem parseStringPlainAfterFind_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s1 : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s1) (hlenBody : len ≤ body.length) :
    StringOkPending s1
      (parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainAfterFind
  dsimp only
  by_cases hgate :
      (cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true
  · simp only [if_pos hgate]
    cases hkl : effects.cacheLookup s1 body len with
    | mk opt s2 =>
        have hcl := cacheLookup_facts (effects := effects) heff
          (s := s1) (bytes := body) (len := len) hinv hlenBody
        dsimp only at hcl
        rw [hkl] at hcl
        dsimp only at hcl
        rcases hcl with ⟨hinv2, hsnk2, hmemKey, hheapCL, hsingleCL, htableCL⟩
        have hp12 : s2.snk.base.pending = s1.snk.base.pending :=
          congrArg (fun st : FusedDomState => st.base.pending) hsnk2
        try dsimp only
        cases opt with
        | none =>
            try dsimp only
            have hcons := parseStringPlainConstruct_pending (effects := effects)
              heff s2 cacheable cacheKeys high close bodyStart len body
              hinv2 hlenBody
            exact StringOkPending.congr_base_pending hp12 hcons
        | some key =>
            try dsimp only
            have hliveKey : s2.snk.base.refs.inv.heap.live key = true := by
              have hmem := hmemKey key rfl
              have hliveOld := hinv.keyCacheValid.live key hmem
              have hinvEq : s2.snk.base.refs.inv = s1.snk.base.refs.inv :=
                congrArg (fun st : FusedDomState => st.base.refs.inv) hsnk2
              rw [hinvEq]
              exact hliveOld
            cases hpc : effects.pushCached s2 key with
            | mk s3 res =>
                cases res with
                | error f =>
                    try dsimp only
                    simp only [StringOkPending]
                | ok u =>
                    cases u
                    try dsimp only
                    have hsh := pushCached_shape (S := S)
                      (effects := effects) heff (s := s2) (s' := s3)
                      (obj := key) (res := .ok ()) hinv2 hliveKey hpc
                    rcases hsh with ⟨hinv3, hstk3, hrt3, hfrm3, hroot3, hheap3⟩
                    have hp23 : s3.snk.base.pending = s2.snk.base.pending :=
                      pushCached_ok_pending (S := S) (effects := effects)
                        heff (s := s2) (s' := s3) (obj := key)
                        hinv2 hliveKey hpc
                    by_cases hcache : cacheable = true
                    · simp only [if_pos hcache]
                      have hlive3 := parserInv_rootSlot_live (S := S)
                        hinv3 hroot3
                      have hpR := rememberKey_pending (effects := effects) heff
                        (s := s3) (bytes := body) (len := len) (obj := key)
                        hinv3 hlive3
                      simp only [StringOkPending]
                      intro hp
                      simpa [hpR, hp23, hp12] using hp
                    · simp only [if_neg hcache]
                      simp only [StringOkPending]
                      intro hp
                      simpa [hp23, hp12] using hp
  · simp only [if_neg hgate]
    exact parseStringPlainConstruct_pending (effects := effects) heff s1
      cacheable cacheKeys high close bodyStart len body hinv hlenBody

private theorem parseStringPlainSource_pending {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s0 : ParserState) (cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s0) (hlenBody : len ≤ body.length) :
    StringOkPending s0
      (parseStringPlainSource effects s0 cacheKeys high close bodyStart len
        body) := by
  unfold parseStringPlainSource
  dsimp only
  by_cases hck : cacheKeys = true
  · simp only [if_pos hck]
    by_cases husable :
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0) = true
    · rw [if_pos husable]
      cases hfk : FusedFindKeyDenotes s0.snk.base body len with
      | mk opt bstate =>
          try dsimp only
          generalize hs1 :
              ({ s0 with snk := { s0.snk with base := bstate } } : ParserState) = s1
          have hfkSnd : bstate =
              (FusedFindKeyDenotes s0.snk.base body len).2 :=
            (congrArg Prod.snd hfk).symm
          have hfkFst : opt =
              (FusedFindKeyDenotes s0.snk.base body len).1 :=
            (congrArg Prod.fst hfk).symm
          have hsEq : s1 =
              { s0 with snk := { s0.snk with base :=
                (FusedFindKeyDenotes s0.snk.base body len).2 } } := by
            rw [<- hs1]
            exact congrArg (fun b => ({ s0 with snk :=
              { s0.snk with base := b } } : ParserState)) hfkSnd
          have hf := fusedFindKey_parserInv (S := S) (s := s0)
            hinv body len
          dsimp only at hf
          rcases hf with ⟨hinv1Exp, hsr1Exp, hliveExp⟩
          have hinv1 : ParserInv S s1 := by
            simpa [hsEq] using hinv1Exp
          have hp1 : s1.snk.base.pending = s0.snk.base.pending := by
            have hfl := FusedFindKeyDenotes_pending_local s0.snk.base body len
            simpa [hsEq] using hfl
          have hliveOpt : ∀ key : ObjId, opt = some key ->
              s1.snk.base.refs.inv.heap.live key = true := by
            intro key hkey
            have hkey' :
                (FusedFindKeyDenotes s0.snk.base body len).1 = some key := by
              rw [<- hfkFst]
              exact hkey
            have hl := hliveExp key hkey'
            simpa [hsEq] using hl
          cases opt with
          | some key =>
              try dsimp only
              cases hpc : effects.pushCached s1 key with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      try dsimp only
                      simp only [StringOkPending]
                  | ok u =>
                      cases u
                      try dsimp only
                      have hliveKey := hliveOpt key rfl
                      have hp2 := pushCached_ok_pending (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (obj := key) hinv1 hliveKey hpc
                      simp only [StringOkPending]
                      intro hp
                      simpa [hp2, hp1] using hp
          | none =>
              try dsimp only
              have haf := parseStringPlainAfterFind_pending
                (effects := effects) heff s1
                (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
                cacheKeys high close bodyStart len body hinv1 hlenBody
              exact StringOkPending.congr_base_pending hp1 haf
    · rw [if_neg husable]
      exact parseStringPlainAfterFind_pending (effects := effects) heff s0
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
        cacheKeys high close bodyStart len body hinv hlenBody
  · have hcond :
        ¬((if cacheKeys = true then
              decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
            else false) = true) := by
      simp [hck]
    rw [if_neg hcond]
    exact parseStringPlainAfterFind_pending (effects := effects) heff s0
      (if cacheKeys = true then
        decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
      else false)
      cacheKeys high close bodyStart len body hinv hlenBody

/-- Successful string parses never clear an existing pending failure mark. -/
theorem parseStringSource_ok_pending {S : Singletons}
    (effects : ParserStringEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s) {cacheKeys : Bool}
    {t : ParserState}
    (h : parseStringSource effects s cacheKeys = .ok t) :
    s.snk.base.pending ≠ none → t.snk.base.pending ≠ none := by
  unfold parseStringSource at h
  dsimp only at h
  cases hs : parserStringScanSource effects s s.i with
  | accepted s' =>
      simp only [hs] at h
      cases h
      have hscan := parserStringScanSource_pending (effects := effects)
        hSpec s s.i hinv
      rw [hs] at hscan
      simpa [ParserStringScanPending] using hscan
  | error s' e =>
      simp only [hs] at h
      cases h
  | done s0 close special high =>
      simp only [hs] at h
      have hscan := parserStringScanSource_pending (effects := effects)
        hSpec s s.i hinv
      rw [hs] at hscan
      have hpend0 : s0.snk.base.pending = s.snk.base.pending := by
        simpa [ParserStringScanPending] using hscan
      have hshape := parserStringScanSource_shape (effects := effects) hSpec
        s s.i hinv
      rw [hs] at hshape
      rcases hshape with ⟨hsrDone, hinv0, hdocEq, hnEq, hstart, hcloseScan⟩
      have hclosele : close ≤ s0.n := by
        have h0n : s0.n = s.n := hnEq
        omega
      have hbodyLen := parserBodyBytes_length_local (s := s0)
        (bodyStart := s.i + 1) (close := close)
        hinv0.docShape hstart hclosele
      have hlenBody : close - (s.i + 1) ≤
          (parserBodyBytes s0 (s.i + 1) close).length :=
        Eq.mp (congrArg (fun n => close - (s.i + 1) ≤ n) hbodyLen.symm)
          (Nat.le_refl _)
      intro hp
      by_cases hspecial : ¬ special
      · rw [if_pos hspecial] at h
        have hplain := parseStringPlainSource_pending (effects := effects) hSpec
          s0 cacheKeys high close (s.i + 1) (close - (s.i + 1))
          (parserBodyBytes s0 (s.i + 1) close) hinv0 hlenBody
        rw [h] at hplain
        simp only [StringOkPending] at hplain
        apply hplain
        rw [hpend0]
        exact hp
      · rw [if_neg hspecial] at h
        have hstg := parseEscapedStagedSource_pending (effects := effects) hSpec
          s0 s.i (s.i + 1) close hinv0 hclosele
        rw [h] at hstg
        simp only [StringOkPending] at hstg
        apply hstg
        rw [hpend0]
        exact hp

/-! ## Concrete realization of the string effect interface -/

/-- Select a source-denoted constructor result when one exists; otherwise return
the source constructor's generic `PyError` failure for any input length.  The
success branch is preferred whenever a successful lifted witness exists, so a
parser state carrying document or outcome cells does not force the fallback. -/
noncomputable def chooseEffectCall
    (P : ParserState → ObjId → Prop) (s : ParserState) :
    Except Fail (ParserState × ObjId) := by
  classical
  exact if h : ∃ s' o, P s' o then
    let s' := Classical.choose h
    let o := Classical.choose (Classical.choose_spec h)
    .ok (s', o)
  else .error .pyError

/-- The concrete `ParserStringEffects` instance over an allocator and
environment, with success-prioritized selectors over the parser-framed lifted
constructor relations. -/
noncomputable def sourceStringEffects (S : Singletons) (A : AllocOp) (E : Env) :
    ParserStringEffects S where
  A := A
  E := E
  newAscii := fun s bytes =>
    chooseEffectCall (fun s' o =>
      ParserNewAsciiStringOk S E s s' bytes o) s
  newUnicodeKnown := fun s bytes nchars maxchar =>
    chooseEffectCall (fun s' o =>
      ParserNewUnicodeKnownOk S E s s' bytes nchars maxchar o) s
  newUnicodeFromCodes := fun s codes nchars maxchar =>
    chooseEffectCall (fun s' o =>
      ParserNewUnicodeFromCodesOk S E s s' codes nchars maxchar o) s
  pushBuilt := fun s built => sinkPushBuiltCall A E s built
  pushCached := fun s obj => sinkPushCachedCall A s obj
  rememberKey := fun s bytes len obj => parserRememberKeyInv A s bytes len obj
  cacheLookup := fun s bytes len => keyCacheLookupInv s bytes len
  cacheStore := fun s bytes len obj =>
    let out := keyCacheStore s.keyCache s.snk.base.refs.inv bytes len obj
    { s with
        keyCache := out.1,
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := out.2 } } } }

private theorem psw_chooseEffectCall_ok {P : ParserState -> ObjId -> Prop}
    {s s' : ParserState} {o : ObjId}
    (h : chooseEffectCall P s = .ok (s', o)) : P s' o := by
  classical
  unfold chooseEffectCall at h
  split at h
  · rename_i hex
    have hspec := Classical.choose_spec hex
    have hp := Classical.choose_spec hspec
    injection h with hpair
    injection hpair with hs ho
    rw [← hs, ← ho]
    exact hp
  · cases h

private theorem psw_chooseEffectCall_err {P : ParserState -> ObjId -> Prop}
    {s : ParserState} {f : Fail}
    (h : chooseEffectCall P s = .error f) : f = .pyError := by
  classical
  unfold chooseEffectCall at h
  split at h
  · cases h
  · injection h with hf
    exact hf.symm

private theorem psw_chooseEffectCall_of_exists {P : ParserState -> ObjId -> Prop}
    {s : ParserState} (hex : ∃ s' o, P s' o) :
    ∃ s' o, chooseEffectCall P s = .ok (s', o) ∧ P s' o := by
  classical
  refine ⟨Classical.choose hex,
    Classical.choose (Classical.choose_spec hex), ?_,
    Classical.choose_spec (Classical.choose_spec hex)⟩
  unfold chooseEffectCall
  rw [dif_pos hex]

/-! ## Non-vacuity witness statements -/

/-- Concrete document for a multi-block body: 34 `a` bytes between quotes. -/
def witnessLongStringDoc : Bytes :=
  ByteString.literal
    ((0x22 : UInt8) :: (List.replicate 34 (0x61 : UInt8) ++ [0x22]))

/-- The branch-class witness conjunction for `Parser.parseString` evaluated
with the concrete `sourceStringEffects` instance over `sampleSingletons`,
`m1Alloc` and `dictEnv`.  Accepted branches require an actual `.ok` outcome
with the exact cursor, `ParserInv`, root slot and constructed string value;
refusal branches require the exact refusal record and `ParserInv`.  Both
`cacheKeys` values are exercised, including the plain ASCII path and the key
cache lookup/store path. -/
private theorem ws_occurs_le_cons (a x : ObjId) (l : List ObjId) :
    l.occurs x ≤ (a :: l).occurs x := by
  rw [List.occurs_cons]
  by_cases h : a = x
  · simp [h]
  · simp [h]

private theorem ws_memOverlayWF (m : Mem) (id : AllocId) (c : Cell)
    (hm : m.WF) : (parserMemOverlayCell m id c).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold parserMemOverlayCell
    exact List.nodup_filter (fun j => decide (j ≠ id)) hm.freeList_nodup
  · intro j hj
    unfold parserMemOverlayCell at hj ⊢
    rcases List.mem_filter.mp hj with ⟨hmem, hp⟩
    have hne : j ≠ id := decide_eq_true_eq.mp hp
    have hnone := hm.freeList_dead j hmem
    simp [hne, hnone]
  · intro j cj hc
    unfold parserMemOverlayCell at hc ⊢
    by_cases hji : j = id
    · rw [hji] at hc ⊢
      simp only [if_true] at hc ⊢
      injection hc with hcEq
      subst hcEq
      rfl
    · simp only [if_neg hji] at hc ⊢
      exact hm.live_gen j cj hc
  · intro j hj
    unfold parserMemOverlayCell at hj ⊢
    rcases List.mem_filter.mp hj with ⟨hmem, _⟩
    have hlt := hm.freeList_lt j hmem
    exact Nat.lt_of_lt_of_le hlt (Nat.le_max_left _ _)
  · intro j hne
    unfold parserMemOverlayCell at hne ⊢
    by_cases hji : j = id
    · rw [hji] at hne ⊢
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self id) (Nat.le_max_right _ _)
    · simp only [if_neg hji] at hne ⊢
      exact Nat.lt_of_lt_of_le (hm.live_lt j hne) (Nat.le_max_left _ _)
  · intro j hge
    unfold parserMemOverlayCell at hge ⊢
    by_cases hji : j = id
    · rw [hji] at hge ⊢
      have hle : id + 1 ≤ Nat.max m.nextId (id + 1) := Nat.le_max_right _ _
      have hbad : id + 1 ≤ id := Nat.le_trans hle (by simpa [hji] using hge)
      exact False.elim ((Nat.not_succ_le_self id) hbad)
    · have hge' : Nat.max m.nextId (id + 1) ≤ j := by
        simpa [parserMemOverlayCell] using hge
      simp only [if_neg hji]
      exact hm.beyond j (Nat.le_trans (Nat.le_max_left _ _) hge')

private theorem ws_alloc_lookup_self {s : Invocation} {o : ObjId}
    {obj : PyObject} (hfresh : o ∉ s.heap.objects) :
    (s.alloc o obj).heap.lookup o =
      some { obj := obj, refcnt := 1, immortal := false } := by
  unfold Invocation.alloc
  rw [Heap.lookup_append_of_none (Heap.lookup_eq_none_of_not_mem_objects hfresh)]
  simp

private theorem ws_errRefs_alloc (s : Invocation) (o : ObjId)
    (obj : PyObject) :
    (s.alloc o obj).errRefs = s.errRefs := by
  simp [Invocation.alloc, Invocation.errRefs]

private theorem ws_not_mem_errRefs_of_fresh {S : Singletons}
    {inv : Invocation} (hms : Invocation.MultiSafe S inv) {o : ObjId}
    (hfresh : o ∉ inv.heap.objects) : o ∉ inv.errRefs := by
  intro hmem
  have hlive := Invocation.errRefs_live_of_exceptionRefsLive hms.2.1 o hmem
  unfold Heap.live at hlive
  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
  simp at hlive

private theorem ws_not_mem_keyCache_ids_of_fresh {S : Singletons}
    {inv : Invocation} {kc : GlobalKeyCache} (hv : KeyCacheValid S kc inv)
    {o : ObjId} (hfresh : o ∉ inv.heap.objects) : o ∉ kc.ids := by
  intro hmem
  have hlive := hv.live o hmem
  unfold Heap.live at hlive
  rw [Heap.lookup_eq_none_of_not_mem_objects hfresh] at hlive
  simp at hlive

private theorem ws_trackedOccurs_inv_eq {st1 st2 : FusedDomState}
    (hstack : st2.base.refs.stack = st1.base.refs.stack)
    (hroot : st2.base.refs.root = st1.base.refs.root)
    (hkey : st2.base.keyCache = st1.base.keyCache) (x : ObjId) :
    st2.trackedOccurs x = st1.trackedOccurs x :=
  parserDom_trackedOccurs_eq_of_stack_root_key hstack hroot hkey

/-- Re-prove `ParserInv` when only the receiver invocation and the M1 memory
are replaced by a fresh allocation and its parser-framed overlay cell. -/
private theorem ws_parserInv_of_alloc_overlay {S : Singletons} {s : ParserState}
    {o : ObjId} {obj : PyObject} {cell : Cell}
    (hinv : ParserInv S s)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hmemWF : (parserMemOverlayCell s.mem o cell).WF)
    (hms : Invocation.MultiSafe S (s.snk.base.refs.inv.alloc o obj)) :
    let t : Invocation := s.snk.base.refs.inv.alloc o obj
    let s' : ParserState :=
      { s with
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with inv := t } } },
          mem := parserMemOverlayCell s.mem o cell }
    ParserInv S s' := by
  intro t s'
  have hownedMono : ∀ x, s.snk.base.refs.inv.owned.occurs x ≤ t.owned.occurs x := by
    intro x
    change s.snk.base.refs.inv.owned.occurs x ≤
      (o :: s.snk.base.refs.inv.owned).occurs x
    exact ws_occurs_le_cons o x s.snk.base.refs.inv.owned
  have herrEq : t.errRefs = s.snk.base.refs.inv.errRefs :=
    ws_errRefs_alloc s.snk.base.refs.inv o obj
  have herrDisj : ∀ x ∈ s.keyCache.ids, x ∉ t.errRefs := by
    intro x hx hmem
    rw [herrEq] at hmem
    exact hinv.keyCacheValid.err_disjoint x hx hmem
  have htrEq : ∀ x, s'.snk.trackedOccurs x = s.snk.trackedOccurs x := by
    intro x
    exact ws_trackedOccurs_inv_eq (st1 := s.snk) (st2 := s'.snk)
      rfl rfl rfl x
  have hdom : FusedDomInv S s'.mem s'.snk := by
    refine ⟨hmemWF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hinv.dom.valid with ⟨hrefsValid, hstackLe, hcapLe, hframesLe,
        hstarts, hscratchOld, hkcOld⟩
      rcases hrefsValid with ⟨hmOld, hboundOld⟩
      refine ⟨⟨hms, ?_⟩, hstackLe, hcapLe, hframesLe, hstarts, ?_, ?_⟩
      · intro x
        exact Nat.le_trans (hboundOld x) (hownedMono x)
      · show s.snk.base.scratch.WF s'.mem
        rw [hscratch]
        simp [ScratchState.WF, ScratchState.empty]
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.framesOrdered
    · intro hon
      have hon' : s.snk.base.onHeap = true := by
        rw [show s'.snk.base.onHeap = s.snk.base.onHeap from rfl] at hon
        exact hon
      rw [honHeap] at hon'
      cases hon'
    · intro hon
      have hon' : s.snk.base.onHeap = false := hon
      obtain ⟨hnone, hcap⟩ := hinv.dom.inlineStack hon'
      exact ⟨hnone, hcap⟩
    · refine ⟨?_, ?_⟩
      · constructor
        · intro _
          have := hinv.dom.cachePtrInv.1.mp hkcNone
          exact this
        · intro _
          exact hkcNone
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.refsCacheEmpty
    · intro x
      rw [htrEq x]
      exact Nat.le_trans (hinv.dom.trackedBound x) (hownedMono x)
    · intro sp cp hsp hcp
      exact hinv.dom.stackCacheDistinct sp cp hsp hcp
    · intro sp q hsp hq
      exact hinv.dom.stackScratchDistinct sp q hsp hq
    · intro cp q hcp hq
      exact hinv.dom.cacheScratchDistinct cp q hcp hq
  have hkcv : KeyCacheValid S s.keyCache t :=
    parserDom_keyCacheValid_congr_inv hinv.keyCacheValid hms
      (fun x => Nat.le_trans (hinv.keyCacheValid.owned_bound x) (hownedMono x))
      herrDisj
  refine ⟨?_, ?_, ?_, hdom, hkcv, ?_⟩
  · simpa [s'] using hinv.docShape
  · simpa [s'] using hinv.cursorBound
  · simpa [s', ParserRefusalWellFormed] using hinv.refusalWellFormed
  · intro x
    rw [htrEq x]
    exact Nat.le_trans (hinv.combinedOwned x) (hownedMono x)

/-- Re-prove `ParserInv` when only the receiver invocation is replaced by a
fresh allocation (the M1 memory is unchanged). -/
private theorem parserInv_of_alloc_only {S : Singletons} {s : ParserState}
    {o : ObjId} {obj : PyObject}
    (hinv : ParserInv S s)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hkcNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hms : Invocation.MultiSafe S (s.snk.base.refs.inv.alloc o obj)) :
    let t : Invocation := s.snk.base.refs.inv.alloc o obj
    let s' : ParserState :=
      { s with
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with inv := t } } } }
    ParserInv S s' := by
  intro t s'
  have hownedMono : ∀ x, s.snk.base.refs.inv.owned.occurs x ≤ t.owned.occurs x := by
    intro x
    change s.snk.base.refs.inv.owned.occurs x ≤
      (o :: s.snk.base.refs.inv.owned).occurs x
    exact ws_occurs_le_cons o x s.snk.base.refs.inv.owned
  have herrEq : t.errRefs = s.snk.base.refs.inv.errRefs :=
    ws_errRefs_alloc s.snk.base.refs.inv o obj
  have herrDisj : ∀ x ∈ s.keyCache.ids, x ∉ t.errRefs := by
    intro x hx hmem
    rw [herrEq] at hmem
    exact hinv.keyCacheValid.err_disjoint x hx hmem
  have htrEq : ∀ x, s'.snk.trackedOccurs x = s.snk.trackedOccurs x := by
    intro x
    exact ws_trackedOccurs_inv_eq (st1 := s.snk) (st2 := s'.snk)
      rfl rfl rfl x
  have hdom : FusedDomInv S s'.mem s'.snk := by
    refine ⟨hinv.dom.wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hinv.dom.valid with ⟨hrefsValid, hstackLe, hcapLe, hframesLe,
        hstarts, hscratchOld, hkcOld⟩
      rcases hrefsValid with ⟨hmOld, hboundOld⟩
      refine ⟨⟨hms, ?_⟩, hstackLe, hcapLe, hframesLe, hstarts, ?_, ?_⟩
      · intro x
        exact Nat.le_trans (hboundOld x) (hownedMono x)
      · show s.snk.base.scratch.WF s'.mem
        rw [hscratch]
        simp [ScratchState.WF, ScratchState.empty]
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.framesOrdered
    · intro hon
      have hon' : s.snk.base.onHeap = true := hon
      rw [honHeap] at hon'
      cases hon'
    · intro hon
      have hon' : s.snk.base.onHeap = false := hon
      obtain ⟨hnone, hcap⟩ := hinv.dom.inlineStack hon'
      exact ⟨hnone, hcap⟩
    · refine ⟨?_, ?_⟩
      · constructor
        · intro _
          have := hinv.dom.cachePtrInv.1.mp hkcNone
          exact this
        · intro _
          exact hkcNone
      · intro kc hkc
        rw [hkcNone] at hkc
        cases hkc
    · exact hinv.dom.refsCacheEmpty
    · intro x
      rw [htrEq x]
      exact Nat.le_trans (hinv.dom.trackedBound x) (hownedMono x)
    · intro sp cp hsp hcp
      exact hinv.dom.stackCacheDistinct sp cp hsp hcp
    · intro sp q hsp hq
      exact hinv.dom.stackScratchDistinct sp q hsp hq
    · intro cp q hcp hq
      exact hinv.dom.cacheScratchDistinct cp q hcp hq
  have hkcv : KeyCacheValid S s.keyCache t :=
    parserDom_keyCacheValid_congr_inv hinv.keyCacheValid hms
      (fun x => Nat.le_trans (hinv.keyCacheValid.owned_bound x) (hownedMono x))
      herrDisj
  refine ⟨?_, ?_, ?_, hdom, hkcv, ?_⟩
  · simpa [s'] using hinv.docShape
  · simpa [s'] using hinv.cursorBound
  · simpa [s', ParserRefusalWellFormed] using hinv.refusalWellFormed
  · intro x
    rw [htrEq x]
    exact Nat.le_trans (hinv.combinedOwned x) (hownedMono x)
private theorem ws_FusedPushDenotes_simple_root {A : AllocOp} {E : Env} {m : Mem}
    {st : FusedDomState} {o : ObjId} (hfr : st.base.frames = []) :
    FusedPushDenotes A E m st (some o) = .ok (st.setRoot (some o)) m := by
  unfold FusedPushDenotes
  rw [if_pos hfr]
private theorem ws_nat_le_foldr_max {l : List Nat} {x : Nat} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.le_max_left x (t.foldr max 0)
      · exact Nat.le_trans (ih ht) (Nat.le_max_right a (t.foldr max 0))

/-- Every invocation has an object id outside its heap, owned and borrowed
sets. -/
private theorem ws_exists_fresh_objId (inv : Invocation) :
    ∃ o : ObjId,
      o ∉ inv.heap.objects ∧ o ∉ inv.owned ∧ o ∉ inv.borrowed := by
  let l : List ObjId :=
    (inv.heap.objects ++ inv.owned) ++ inv.borrowed
  let o : ObjId := l.foldr max 0 + 1
  have hnot : o ∉ l := by
    intro hmem
    have hle := ws_nat_le_foldr_max (l := l) (x := o) hmem
    dsimp [o] at hle
    omega
  refine ⟨o, ?_, ?_, ?_⟩
  · intro hm
    exact hnot (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inl hm))))
  · intro hm
    exact hnot (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inr hm))))
  · intro hm
    exact hnot (List.mem_append.mpr (Or.inr hm))
private def wsAsciiOneCell (L : PyUnicodeLayout) (cp : Nat) : Cell :=
  { gen := 0
    extent := L.asciiHeaderSize + 1
    bytes := fun j => if j = L.asciiHeaderSize then
      Zjson.Semantics.Model.wordByte cp 0 else 0
    init := fun j => decide (j < L.asciiHeaderSize + 1)
    refs := 1
    borrows := 0
    owner := .cpython }

/-- Parser-framed Latin-1 cell storing one code point. -/
private def wsLatin1Cell (L : PyUnicodeLayout) (cp : Nat) : Cell :=
  { gen := 0
    extent := L.compactHeaderSize + 1
    bytes := fun j =>
      if j = L.compactHeaderSize then Zjson.Semantics.Model.wordByte cp 0
      else 0
    init := fun j => decide (j < L.compactHeaderSize + 1)
    refs := 1
    borrows := 0
    owner := .cpython }

private theorem wsAsciiOneCell_storage (L : PyUnicodeLayout) (s : ParserState)
    (o : ObjId) (cp : Nat) :
    UnicodeStorageAt L (parserMemOverlayCell s.mem o (wsAsciiOneCell L cp))
      (unicodeAllocPtr o) (unicodeDataOffset L .ascii)
      (unicodeUnitSize .ascii) 1 := by
  refine ⟨wsAsciiOneCell L cp, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [parserMemOverlayCell, unicodeAllocPtr]
  · simp [wsAsciiOneCell, unicodeDataOffset, unicodeUnitSize]

private theorem wsAsciiOneCell_content (L : PyUnicodeLayout) (s : ParserState)
    (o : ObjId) (cp : Nat) :
    UnicodeStorageContent L (parserMemOverlayCell s.mem o (wsAsciiOneCell L cp))
      o ⟨.ascii, [cp]⟩ := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  have hcell : (parserMemOverlayCell s.mem o (wsAsciiOneCell L cp)).cells
      o = some (wsAsciiOneCell L cp) := by
    simp [parserMemOverlayCell]
  have hbytes : ∀ j, j < 1 →
      (wsAsciiOneCell L cp).bytes (0 + L.asciiHeaderSize + 0 * 1 + j) =
      Zjson.Semantics.Model.wordByte cp j := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [wsAsciiOneCell]
  have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (wsAsciiOneCell L cp).toAlloc (0 + L.asciiHeaderSize + 0 * 1) cp 1 hbytes
  simpa [memNat, hcell, Cell.bytesNat, unicodeAllocPtr, unicodeDataOffset,
    unicodeUnitSize] using hbn

private theorem wsLatin1Cell_storage (L : PyUnicodeLayout)
    (s : ParserState) (o : ObjId) (cp : Nat) :
    UnicodeStorageAt L (parserMemOverlayCell s.mem o (wsLatin1Cell L cp))
      (unicodeAllocPtr o) (unicodeDataOffset L .latin1)
      (unicodeUnitSize .latin1) 1 := by
  refine ⟨wsLatin1Cell L cp, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [parserMemOverlayCell, unicodeAllocPtr]
  · simp [wsLatin1Cell, unicodeDataOffset, unicodeUnitSize]

private theorem wsLatin1Cell_content (L : PyUnicodeLayout)
    (s : ParserState) (o : ObjId) (cp : Nat) :
    UnicodeStorageContent L
      (parserMemOverlayCell s.mem o (wsLatin1Cell L cp)) o
      ⟨.latin1, [cp]⟩ := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0
  have hcell : (parserMemOverlayCell s.mem o (wsLatin1Cell L cp)).cells
      o = some (wsLatin1Cell L cp) := by
    simp [parserMemOverlayCell]
  have hbytes : ∀ j, j < 1 →
      (wsLatin1Cell L cp).bytes (0 + L.compactHeaderSize + 0 * 1 + j) =
      Zjson.Semantics.Model.wordByte cp j := by
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [wsLatin1Cell]
  have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (wsLatin1Cell L cp).toAlloc (0 + L.compactHeaderSize + 0 * 1) cp 1 hbytes
  simpa [memNat, hcell, Cell.bytesNat, unicodeAllocPtr, unicodeDataOffset,
    unicodeUnitSize] using hbn
private def wsSimpleSink (st : FusedDomState) : Prop :=
  st.stackPtr = none ∧ st.cachePtr = none ∧ st.cacheElemSize = 0 ∧
    st.base.keyCache = none ∧ st.base.onHeap = false ∧
    st.base.stackCap = fusedInlineNodes ∧ st.base.scratch = ScratchState.empty

private def wsSimpleState (s : ParserState) : Prop :=
  s.mem = Mem.empty ∧ wsSimpleSink s.snk

private theorem ws_newUnicodeKnown_E9_exists {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : wsSimpleState s) :
    ∃ s' o, ParserNewUnicodeKnownOk sampleSingletons dictEnv s s'
      [0xC3, 0xA9] 1 0xE9 o := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := ws_exists_fresh_objId s.snk.base.refs.inv
  let st : PyStr := ⟨.latin1, [0xE9]⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.str st)
  let mem' : Mem := parserMemOverlayCell s.mem o (wsLatin1Cell dictEnv.layout.unicode 0xE9)
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hfreshCell : s.mem.cells o = none := by
    rw [hmemEmpty]
    rfl
  have hmemWF : mem'.WF := by
    dsimp only [mem']
    rw [hmemEmpty]
    exact ws_memOverlayWF Mem.empty o (wsLatin1Cell dictEnv.layout.unicode 0xE9)
      Mem.empty_WF
  have hwidth : unicodeWidthC 0xE9 = 0xE9 := by decide
  have hkind : StrKind.ofMaxChar (unicodeWidthC 0xE9) = .latin1 := by decide
  let hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (1 : Int), .num (unicodeWidthC 0xE9 : Int)] (.newRef o) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨o, [0xE9], by simp [st], ?_, rfl, rfl, ?_⟩
    · intro c hc
      have hc' : c = 0xE9 := by simpa [st] using hc
      subst hc'; decide
    · simp [inv', st, hkind]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (1 : Int) (unicodeWidthC 0xE9 : Int) (.newRef o) [] o st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st]
      kindEq := by simp [st, hkind]
      bound := by
        intro c hc
        have hc' : c = 0xE9 := by simpa [st] using hc
        subst hc'; decide }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew
      (by unfold unicodeWidthC; decide)
  have hcellIs : CellIs inv' o (.str st) := by
    refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact ws_alloc_lookup_self hfresh
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' o st := by
    refine ⟨wsLatin1Cell dictEnv.layout.unicode 0xE9, ?_, ?_, hmemWF, ?_,
      rfl, rfl, ?_, ?_⟩
    · exact hfreshCell
    · rfl
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', st] using wsLatin1Cell_storage dictEnv.layout.unicode s o 0xE9
    · simpa [s', mem', st] using
        wsLatin1Cell_content dictEnv.layout.unicode s o 0xE9
  have hinv' : ParserInv sampleSingletons s' :=
    ws_parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := o)
      (obj := .str st) (cell := wsLatin1Cell dictEnv.layout.unicode 0xE9)
      hinv hscratch hkcNone honHeap hmemWF hms
  have hdecode : ModelFused.decodeBody (ByteString.literal [0xC3, 0xA9]) 0 2
      = some [0xE9] := by decide
  have hmax : parserMaxCodePoint [0xE9] = 0xE9 := by decide
  refine ⟨s', o, ?_⟩
  refine ⟨.newRef o, [], st, [0xE9], hnew, rfl, hdecode, by simp [st],
    ?_, ?_, ?_, ?_, ?_, ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl,
    rfl, rfl, rfl, ?_⟩
  · simp [hmax]
  · decide
  · intro c hc
    have hc' : c = 0xE9 := by simpa [st] using hc
    subst hc'; decide
  · simp [st, hkind]
  · simp [st]
  · simp [st]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem ws_newUnicodeFromCodes_0041_exists {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : wsSimpleState s) :
    ∃ s' o, ParserNewUnicodeFromCodesOk sampleSingletons dictEnv s s'
      [0x41] 1 0 o := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := ws_exists_fresh_objId s.snk.base.refs.inv
  let st : PyStr := ⟨.ascii, [0x41]⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.str st)
  let mem' : Mem := parserMemOverlayCell s.mem o (wsAsciiOneCell dictEnv.layout.unicode 0x41)
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hfreshCell : s.mem.cells o = none := by
    rw [hmemEmpty]
    rfl
  have hmemWF : mem'.WF := by
    dsimp only [mem']
    rw [hmemEmpty]
    exact ws_memOverlayWF Mem.empty o (wsAsciiOneCell dictEnv.layout.unicode 0x41)
      Mem.empty_WF
  have hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (1 : Int), .num (unicodeCallMaxchar 0 : Int)] (.newRef o) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨o, [0x41], by simp [st], ?_, rfl, rfl, ?_⟩
    · intro c hc
      have hc' : c = 0x41 := by simpa [st] using hc
      subst hc'; decide
    · simp [inv', st, StrKind.ofMaxChar, unicodeCallMaxchar, unicodeWidthC]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (1 : Int) (unicodeCallMaxchar 0 : Int) (.newRef o) [] o st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st]
      kindEq := by simp [st, StrKind.ofMaxChar, unicodeCallMaxchar, unicodeWidthC]
      bound := by
        intro c hc
        have hc' : c = 0x41 := by simpa [st] using hc
        subst hc'; decide }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew
      (by unfold unicodeCallMaxchar unicodeWidthC; decide)
  have hcellIs : CellIs inv' o (.str st) := by
    refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact ws_alloc_lookup_self hfresh
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' o st := by
    refine ⟨wsAsciiOneCell dictEnv.layout.unicode 0x41, ?_, ?_, hmemWF, ?_,
      rfl, rfl, ?_, ?_⟩
    · exact hfreshCell
    · rfl
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', st] using wsAsciiOneCell_storage dictEnv.layout.unicode s o 0x41
    · simpa [s', mem', st] using
        wsAsciiOneCell_content dictEnv.layout.unicode s o 0x41
  have hinv' : ParserInv sampleSingletons s' :=
    ws_parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := o)
      (obj := .str st) (cell := wsAsciiOneCell dictEnv.layout.unicode 0x41)
      hinv hscratch hkcNone honHeap hmemWF hms
  let q : ObjId := o + 1
  let codeCell : Cell :=
    { gen := 0, extent := 4
      bytes := fun j => if j < 4 then Zjson.Semantics.Model.wordByte 0x41 j else 0
      init := fun j => decide (j < 4)
      refs := 1, borrows := 0, owner := .zig }
  let mCode : Mem := parserMemOverlayCell s.mem q codeCell
  let codes : Ptr :=
    { prov := { id := q, gen := 0 }, offset := 0, width := 4,
      isConst := false, borrowed := false }
  have hqne : q ≠ o := by
    intro h
    exact Nat.succ_ne_self o (by simpa [q] using h)
  have hmCodeWF : mCode.WF := by
    dsimp only [mCode]
    rw [hmemEmpty]
    exact ws_memOverlayWF Mem.empty q codeCell Mem.empty_WF
  have hcodeCell : mCode.cells q = some codeCell := by
    simp [mCode, parserMemOverlayCell]
  have hread : ∀ q', q' < 1 → codes.Readable mCode q' := by
    intro q' hq'
    have hq0 : q' = 0 := by omega
    subst hq0
    refine ⟨codeCell, ?_, rfl, ?_, ?_⟩
    · simpa [codes] using hcodeCell
    · simp [codes, codeCell]
    · intro k hk
      have hk4 : k < 4 := by simpa [codes] using hk
      simp [codes, codeCell, hk4]
  have hload : codes.load? mCode 0 = .ok 0x41 := by
    have hbytes : ∀ j, j < 4 →
        codeCell.bytes (0 + j) = Zjson.Semantics.Model.wordByte 0x41 j := by
      intro j hj
      simp [codeCell, hj]
    have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
      codeCell.toAlloc 0 0x41 4 hbytes
    unfold Ptr.load?
    have hcellq : mCode.cells codes.prov.id = some codeCell := by
      simp [mCode, codes, parserMemOverlayCell]
    rw [hcellq]
    simp [codes, codeCell]
    change codeCell.bytesNat 0 4 = (0x41 : Nat)
    unfold Cell.bytesNat
    rw [hbn]
  have hcodesVal : unicodeFromCodesValues mCode codes 1 (unicodeWidthC 0) = [0x41] := by
    unfold unicodeFromCodesValues unicodeCodeWord
    simp [hload, unicodeWidthC, unicodeFromCodesMask]
  have hkind : StrKind.ofMaxChar (unicodeCallMaxchar 0) = .ascii := by
    decide
  refine ⟨s', o, ?_⟩
  refine ⟨codes, mCode, .newRef o, [], st, hnew, rfl, by simp [st],
    by simp [st], ?_, by simp [st], hkind, by decide, rfl, hqne, hread,
    hmCodeWF, ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl, rfl, rfl,
    rfl, ?_⟩
  · simpa using hcodesVal.symm
  · intro id hido hidq
    have hidq' : id ≠ q := by simpa [codes] using hidq
    simp [mCode, parserMemOverlayCell, hidq']
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Witness-state shapes and push helpers -/

private theorem ws_witnessState_simple (doc : Bytes) (i : Nat) :
    wsSimpleState (witnessState doc i witnessRootSink) := by
  refine ⟨rfl, ?_⟩
  simp [wsSimpleSink, witnessState, witnessRootSink, witnessSink]

private theorem ws_witnessState_inv (doc : Bytes) (i : Nat)
    (hi : i ≤ doc.size) :
    ParserInv sampleSingletons (witnessState doc i witnessRootSink) :=
  witnessRootSink_parserInv doc i hi

private theorem ws_pushRoot_call {A : AllocOp} {E : Env}
    {s : ParserState} {o : ObjId}
    (hfr : s.snk.base.frames = []) :
    sinkPushBuiltCall A E s (.ok o) =
      ({ s with snk := s.snk.setRoot (some o) }, .ok ()) := by
  unfold sinkPushBuiltCall FusedPushBuiltDenotes
  dsimp only
  rw [ws_FusedPushDenotes_simple_root (A := A) (E := E) (m := s.mem)
    (st := s.snk) (o := o) hfr]

private theorem ws_pushRoot_inv {S : Singletons} {A : AllocOp} {E : Env}
    {s : ParserState} {o : ObjId}
    (hA : A.Admissible) (hinv : ParserInv S s)
    (hfr : s.snk.base.frames = [])
    (hpre : o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids) :
    let t := { s with snk := s.snk.setRoot (some o) }
    ParserInv S t ∧
    t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧ t.refusal = s.refusal ∧
    t.sawHigh = s.sawHigh ∧ t.cacheOn = s.cacheOn ∧ t.keyCache = s.keyCache ∧
    t.mem = s.mem ∧ t.snk.base.frames = [] ∧
    t.snk.base.refs.inv = s.snk.base.refs.inv ∧
    t.snk.base.refs.root = some o ∧
    ParserRootSlot t.snk (some o) := by
  intro t
  have herr : ∀ x, (Except.ok o : Except Fail ObjId) = .ok x →
      x ∉ s.snk.base.refs.inv.errRefs := by
    intro x hx
    injection hx with hEq
    subst hEq
    exact hpre.1
  have hslack : ∀ x, (Except.ok o : Except Fail ObjId) = .ok x →
      s.snk.trackedOccurs x + 1 ≤ s.snk.base.refs.inv.owned.occurs x := by
    intro x hx
    injection hx with hEq
    subst hEq
    exact hpre.2.1
  have hkc : ∀ x, (Except.ok o : Except Fail ObjId) = .ok x →
      x ∉ s.keyCache.ids := by
    intro x hx
    injection hx with hEq
    subst hEq
    exact hpre.2.2
  have hcall := ws_pushRoot_call (A := A) (E := E) (s := s) (o := o) hfr
  have hinvP := sinkPushBuiltCallInv (S := S) (A := A) (E := E) hA hinv
    (.ok o) herr hslack hkc
  rcases hinvP with ⟨hPin, hdoc, hn, hi, href, hsaw, hco, hk, -⟩
  have htEq : (sinkPushBuiltCall A E s (.ok o)).1 = t := by
    rw [hcall]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← htEq]; exact hPin
  · rw [← htEq]; exact hdoc
  · rw [← htEq]; exact hn
  · rw [← htEq]; exact hi
  · rw [← htEq]; exact href
  · rw [← htEq]; exact hsaw
  · rw [← htEq]; exact hco
  · rw [← htEq]; exact hk
  · rfl
  · simpa [t, FusedDomState.setRoot] using hfr
  · rfl
  · rfl
  · show ParserRootSlot
      ({ s with snk := s.snk.setRoot (some o) } : ParserState).snk (some o)
    unfold ParserRootSlot
    have hf : ({ s with snk := s.snk.setRoot (some o) } : ParserState).snk.base.frames = [] := by
      simp [FusedDomState.setRoot, hfr]
    rw [hf]
    simp [FusedDomState.setRoot]

/-! ## Storage cells for witness constructions -/

private def wsSingleCell (header unit cp : Nat) : Cell :=
  { gen := 0
    extent := header + unit
    bytes := fun j => if header ≤ j ∧ j < header + unit then
      Zjson.Semantics.Model.wordByte cp (j - header) else 0
    init := fun j => decide (j < header + unit)
    refs := 1, borrows := 0, owner := .cpython }

private theorem wsSingleCell_storage (L : PyUnicodeLayout) (m : Mem) (o : ObjId)
    (kind : StrKind) (cp : Nat) :
    UnicodeStorageAt L
      (parserMemOverlayCell m o
        (wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp))
      (unicodeAllocPtr o) (unicodeDataOffset L kind) (unicodeUnitSize kind) 1 := by
  refine ⟨wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp,
    ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [parserMemOverlayCell, unicodeAllocPtr]
  · simp [wsSingleCell]

private theorem wsSingleCell_content (L : PyUnicodeLayout) (m : Mem) (o : ObjId)
    (kind : StrKind) (cp : Nat) :
    UnicodeStorageContent L
      (parserMemOverlayCell m o
        (wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp)) o
      ⟨kind, [cp]⟩ := by
  intro i hi
  have hi0 : i = 0 := by simp at hi; omega
  subst i
  change memNat (parserMemOverlayCell m o
      (wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp))
    (unicodeAllocPtr o)
    (0 + unicodeDataOffset L kind + 0 * unicodeUnitSize kind)
    (unicodeUnitSize kind) = cp % 2 ^ (8 * unicodeUnitSize kind)
  have hcell : (parserMemOverlayCell m o
      (wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp)).cells o =
      some (wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp) := by
    simp [parserMemOverlayCell]
  have hbytes : ∀ j, j < unicodeUnitSize kind →
      (wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp).bytes
        (0 + unicodeDataOffset L kind + 0 * unicodeUnitSize kind + j) =
      Zjson.Semantics.Model.wordByte cp j := by
    intro j hj
    have hidx : 0 + unicodeDataOffset L kind + 0 * unicodeUnitSize kind + j =
        unicodeDataOffset L kind + j := by omega
    rw [hidx]
    unfold wsSingleCell
    dsimp only
    rw [if_pos ⟨Nat.le_add_right _ _, by omega⟩]
    rw [Nat.add_sub_cancel_left]
  have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (wsSingleCell (unicodeDataOffset L kind) (unicodeUnitSize kind) cp).toAlloc
    (0 + unicodeDataOffset L kind + 0 * unicodeUnitSize kind)
    cp (unicodeUnitSize kind) hbytes
  simpa [memNat, hcell, Cell.bytesNat, unicodeAllocPtr] using hbn

private def wsAsciiListCell (L : PyUnicodeLayout) (cs : List Nat) : Cell :=
  { gen := 0
    extent := L.asciiHeaderSize + cs.length
    bytes := fun j =>
      if L.asciiHeaderSize ≤ j ∧ j < L.asciiHeaderSize + cs.length then
        Zjson.Semantics.Model.wordByte (cs.getD (j - L.asciiHeaderSize) 0) 0
      else 0
    init := fun j => decide (j < L.asciiHeaderSize + cs.length)
    refs := 1, borrows := 0, owner := .cpython }

private theorem wsAsciiListCell_storage (L : PyUnicodeLayout) (m : Mem) (o : ObjId)
    (cs : List Nat) :
    UnicodeStorageAt L (parserMemOverlayCell m o (wsAsciiListCell L cs))
      (unicodeAllocPtr o) (unicodeDataOffset L .ascii) (unicodeUnitSize .ascii)
      cs.length := by
  refine ⟨wsAsciiListCell L cs, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [parserMemOverlayCell, unicodeAllocPtr]
  · simp [wsAsciiListCell, unicodeDataOffset, unicodeUnitSize]

private theorem wsAsciiListCell_content (L : PyUnicodeLayout) (m : Mem) (o : ObjId)
    (cs : List Nat) :
    UnicodeStorageContent L (parserMemOverlayCell m o (wsAsciiListCell L cs)) o
      ⟨.ascii, cs⟩ := by
  intro i hi
  have hlen : i < cs.length := by simpa using hi
  change memNat (parserMemOverlayCell m o (wsAsciiListCell L cs))
    (unicodeAllocPtr o)
    (0 + unicodeDataOffset L .ascii + i * unicodeUnitSize .ascii)
    (unicodeUnitSize .ascii) = cs.getD i 0 % 2 ^ (8 * unicodeUnitSize .ascii)
  have hcell : (parserMemOverlayCell m o (wsAsciiListCell L cs)).cells o =
      some (wsAsciiListCell L cs) := by simp [parserMemOverlayCell]
  have hbytes : ∀ j, j < unicodeUnitSize .ascii →
      (wsAsciiListCell L cs).bytes
        (0 + unicodeDataOffset L .ascii + i * unicodeUnitSize .ascii + j) =
      Zjson.Semantics.Model.wordByte (cs.getD i 0) j := by
    intro j hj
    have hj0 : j = 0 := by
      simp [unicodeUnitSize] at hj
      omega
    subst j
    have hidx : 0 + unicodeDataOffset L .ascii + i * unicodeUnitSize .ascii + 0 =
        L.asciiHeaderSize + i := by
      simp [unicodeDataOffset, unicodeUnitSize]
    rw [hidx]
    unfold wsAsciiListCell
    dsimp only
    have hcond : L.asciiHeaderSize ≤ L.asciiHeaderSize + i ∧
        L.asciiHeaderSize + i < L.asciiHeaderSize + cs.length := by omega
    rw [if_pos hcond]
    have hsub : L.asciiHeaderSize + i - L.asciiHeaderSize = i :=
      Nat.add_sub_cancel_left _ _
    rw [hsub]
  have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
    (wsAsciiListCell L cs).toAlloc
    (0 + unicodeDataOffset L .ascii + i * unicodeUnitSize .ascii)
    (cs.getD i 0) (unicodeUnitSize .ascii) hbytes
  simpa [memNat, hcell, Cell.bytesNat, unicodeAllocPtr, unicodeDataOffset,
    unicodeUnitSize] using hbn

private theorem ws_newAscii_exists {s : ParserState} {bytes : List UInt8}
    (hinv : ParserInv sampleSingletons s) (hsimple : wsSimpleState s)
    (hbound : ∀ b ∈ bytes, b.toNat ≤ 0x7F) :
    ∃ s' o, ParserNewAsciiStringOk sampleSingletons dictEnv s s' bytes o := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := ws_exists_fresh_objId s.snk.base.refs.inv
  let cs : List Nat := bytes.map (fun b => b.toNat)
  let st : PyStr := ⟨.ascii, cs⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.str st)
  let cell : Cell := wsAsciiListCell dictEnv.layout.unicode cs
  let mem' : Mem := parserMemOverlayCell s.mem o cell
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hfreshCell : s.mem.cells o = none := by
    rw [hmemEmpty]; rfl
  have hmemWF : mem'.WF := by
    dsimp only [mem']
    rw [hmemEmpty]
    exact ws_memOverlayWF Mem.empty o cell Mem.empty_WF
  have h7 : (0x7F : Int).toNat = 0x7F := by decide
  have hk7 : StrKind.ofMaxChar (0x7F : Int).toNat = .ascii := by
    rw [h7]
    decide
  have hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (bytes.length : Int), .num (0x7F : Int)] (.newRef o) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨o, cs, ?_, ?_, rfl, rfl, ?_⟩
    · simp [cs]
    · intro c hc
      have hcmem : c ∈ cs := hc
      unfold cs at hcmem
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hcmem
      simpa [h7] using hbound b hb
    · simp only [inv', st]
      rw [show StrKind.ascii = StrKind.ofMaxChar (0x7F : Int).toNat
        from hk7.symm]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (bytes.length : Int) (0x7F : Int) (.newRef o) [] o st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st, cs]
      kindEq := hk7.symm
      bound := by
        intro c hc
        have hcmem : c ∈ cs := by simpa [st] using hc
        unfold cs at hcmem
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hcmem
        simpa [h7] using hbound b hb }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew (by decide)
  have hcellIs : CellIs inv' o (.str st) := by
    refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact ws_alloc_lookup_self hfresh
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' o st := by
    refine ⟨cell, ?_, ?_, hmemWF, ?_, rfl, rfl, ?_, ?_⟩
    · exact hfreshCell
    · rfl
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', mem', cell, st, cs] using
        wsAsciiListCell_storage dictEnv.layout.unicode s.mem o cs
    · simpa [s', mem', cell, st, cs] using
        wsAsciiListCell_content dictEnv.layout.unicode s.mem o cs
  have hinv' : ParserInv sampleSingletons s' :=
    ws_parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := o)
      (obj := .str st) (cell := cell) hinv hscratch hkcNone honHeap hmemWF hms
  refine ⟨s', o, ?_⟩
  refine ⟨.newRef o, [], st, hnew, rfl, rfl, by simp [st, cs], by simp [st, cs],
    ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro b hb
    simpa [h7] using hbound b hb
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ws_newUnicodeFromCodes_1F600_exists {s : ParserState}
    (hinv : ParserInv sampleSingletons s) (hsimple : wsSimpleState s) :
    ∃ s' o, ParserNewUnicodeFromCodesOk sampleSingletons dictEnv s s'
      [0x1F600] 1 0x1F600 o := by
  obtain ⟨hmemEmpty, hstackPtr, hcachePtr, hcacheElem, hkcNone, honHeap,
    hcap, hscratch⟩ := hsimple
  obtain ⟨o, hfresh, hown, hbor⟩ := ws_exists_fresh_objId s.snk.base.refs.inv
  let st : PyStr := ⟨.ucs4, [0x1F600]⟩
  let inv' : Invocation := s.snk.base.refs.inv.alloc o (.str st)
  let cell : Cell := wsSingleCell (unicodeDataOffset dictEnv.layout.unicode .ucs4)
    (unicodeUnitSize .ucs4) 0x1F600
  let mem' : Mem := parserMemOverlayCell s.mem o cell
  let s' : ParserState :=
    { s with
        snk := { s.snk with
          base := { s.snk.base with
            refs := { s.snk.base.refs with inv := inv' } } },
        mem := mem' }
  have hfreshCell : s.mem.cells o = none := by
    rw [hmemEmpty]; rfl
  have hmemWF : mem'.WF := by
    dsimp only [mem']
    rw [hmemEmpty]
    exact ws_memOverlayWF Mem.empty o cell Mem.empty_WF
  have hcallmax : unicodeCallMaxchar 0x1F600 = 0x1F600 := by decide
  have hwidth : unicodeWidthC 0x1F600 = 0x1F600 := by decide
  have hboundMax : (unicodeCallMaxchar 0x1F600 : Int).toNat = 0x1F600 := by
    rw [hcallmax]
    decide
  have hkInt : StrKind.ofMaxChar (unicodeCallMaxchar 0x1F600 : Int).toNat = .ucs4 := by
    rw [hboundMax]
    decide
  let hpost : (unicodeNew dictEnv).postOk s.snk.base.refs.inv
      [.num (1 : Int), .num (unicodeCallMaxchar 0x1F600 : Int)] (.newRef o) [] inv' := by
    unfold unicodeNew
    dsimp only
    refine ⟨o, [0x1F600], by simp [st], ?_, rfl, rfl, ?_⟩
    · intro c hc
      have hc' : c = 0x1F600 := by simpa [st] using hc
      subst hc'
      rw [hboundMax]
      decide
    · simp only [inv', st]
      rw [show StrKind.ucs4 =
          StrKind.ofMaxChar (unicodeCallMaxchar 0x1F600 : Int).toNat
        from hkInt.symm]
  have hnew : UnicodeNewSuccess dictEnv s.snk.base.refs.inv inv'
      (1 : Int) (unicodeCallMaxchar 0x1F600 : Int) (.newRef o) [] o st :=
    { postOk := hpost
      result := rfl
      freshHeap := hfresh
      state := rfl
      sizeEq := by simp [st]
      kindEq := hkInt.symm
      bound := by
        intro c hc
        have hc' : c = 0x1F600 := by simpa [st] using hc
        subst hc'
        rw [hboundMax]
        decide }
  have hms : Invocation.MultiSafe sampleSingletons inv' :=
    unicodeNewSuccess_multiSafe hinv.dom.valid.1.1 hnew (by
      rw [show (unicodeCallMaxchar 0x1F600 : Int).toNat = 0x1F600 from hboundMax]
      decide)
  have hcellIs : CellIs inv' o (.str st) := by
    refine ⟨{ obj := .str st, refcnt := 1, immortal := false }, ?_, rfl⟩
    exact ws_alloc_lookup_self hfresh
  have hwrite : ParserStringWriteImage dictEnv.layout.unicode s s' o st := by
    refine ⟨cell, ?_, ?_, hmemWF, ?_, rfl, rfl, ?_, ?_⟩
    · exact hfreshCell
    · rfl
    · intro id hid
      simp [s', mem', parserMemOverlayCell, hid]
    · simpa [s', mem', cell, st] using
        wsSingleCell_storage dictEnv.layout.unicode s.mem o .ucs4 0x1F600
    · simpa [s', mem', cell, st] using
        wsSingleCell_content dictEnv.layout.unicode s.mem o .ucs4 0x1F600
  have hinv' : ParserInv sampleSingletons s' :=
    ws_parserInv_of_alloc_overlay (S := sampleSingletons) (s := s) (o := o)
      (obj := .str st) (cell := cell) hinv hscratch hkcNone honHeap hmemWF hms
  let q : ObjId := o + 1
  let codeCell : Cell :=
    { gen := 0, extent := 4
      bytes := fun j => if j < 4 then
        Zjson.Semantics.Model.wordByte 0x1F600 j else 0
      init := fun j => decide (j < 4)
      refs := 1, borrows := 0, owner := .zig }
  let mCode : Mem := parserMemOverlayCell s.mem q codeCell
  let codes : Ptr :=
    { prov := { id := q, gen := 0 }, offset := 0, width := 4,
      isConst := false, borrowed := false }
  have hqne : q ≠ o := by
    intro h
    exact Nat.succ_ne_self o (by simpa [q] using h)
  have hmCodeWF : mCode.WF := by
    dsimp only [mCode]
    rw [hmemEmpty]
    exact ws_memOverlayWF Mem.empty q codeCell Mem.empty_WF
  have hcodeCell : mCode.cells q = some codeCell := by
    simp [mCode, parserMemOverlayCell]
  have hread : ∀ q', q' < 1 → codes.Readable mCode q' := by
    intro q' hq'
    have hq0 : q' = 0 := by omega
    subst hq0
    refine ⟨codeCell, ?_, rfl, ?_, ?_⟩
    · simpa [codes] using hcodeCell
    · simp [codes, codeCell]
    · intro k hk
      have hk4 : k < 4 := by simpa [codes] using hk
      simp [codes, codeCell, hk4]
  have hload : codes.load? mCode 0 = .ok 0x1F600 := by
    have hbytes : ∀ j, j < 4 →
        codeCell.bytes (0 + j) = Zjson.Semantics.Model.wordByte 0x1F600 j := by
      intro j hj
      simp [codeCell, hj]
    have hbn := Zjson.Semantics.Model.Ptr.bytesNat_of_wordByte
      codeCell.toAlloc 0 0x1F600 4 hbytes
    unfold Ptr.load?
    have hcellq : mCode.cells codes.prov.id = some codeCell := by
      simp [mCode, codes, parserMemOverlayCell]
    rw [hcellq]
    simp [codes, codeCell]
    change codeCell.bytesNat 0 4 = (0x1F600 : Nat)
    unfold Cell.bytesNat
    rw [hbn]
  have hmask : unicodeFromCodesMask 0x1F600 = 0xFFFFFFFF := by
    unfold unicodeFromCodesMask
    decide
  have hland : Nat.land 0x1F600 0xFFFFFFFF = 0x1F600 := by decide
  have hcodesVal : unicodeFromCodesValues mCode codes 1 (unicodeWidthC 0x1F600) =
      [0x1F600] := by
    unfold unicodeFromCodesValues unicodeCodeWord
    rw [hwidth]
    change List.map
        (fun o => Nat.land (match codes.load? mCode o with
          | .ok v => v | .error _ => 0) (unicodeFromCodesMask 0x1F600))
        (List.range 1) = [0x1F600]
    rw [hmask]
    have hlist : (List.range 1).map
        (fun o => Nat.land (match codes.load? mCode o with
          | .ok v => v | .error _ => 0) 0xFFFFFFFF) =
        [Nat.land 0x1F600 0xFFFFFFFF] := by
      have hr : List.range 1 = [0] := rfl
      rw [hr]
      change [Nat.land (match codes.load? mCode 0 with
        | .ok v => v | .error _ => 0) 0xFFFFFFFF] =
        [Nat.land 0x1F600 0xFFFFFFFF]
      rw [hload]
    rw [hlist, hland]
  have hkind : StrKind.ofMaxChar (unicodeCallMaxchar 0x1F600) = .ucs4 := by
    decide
  refine ⟨s', o, ?_⟩
  refine ⟨codes, mCode, .newRef o, [], st, hnew, rfl, by simp [st],
    by simp [st], ?_, by simp [st], hkind, by decide, rfl, hqne, hread,
    hmCodeWF, ?_, hcellIs, hms, hwrite, hinv', rfl, rfl, rfl, rfl, rfl,
    rfl, ?_⟩
  · simpa [hwidth] using hcodesVal.symm
  · intro id hido hidq
    have hidq' : id ≠ q := by simpa [codes] using hidq
    simp [mCode, parserMemOverlayCell, hidq']
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Constructor result facts -/

private structure wsCtorFacts (S : Singletons) (s s' : ParserState)
    (o : ObjId) (st : PyStr) : Prop where
  pinv : ParserInv S s'
  cell : CellIs s'.snk.base.refs.inv o (.str st)
  hdoc : s'.doc = s.doc
  hn : s'.n = s.n
  hi : s'.i = s.i
  href : s'.refusal = s.refusal
  hsaw : s'.sawHigh = s.sawHigh
  hkey : s'.keyCache = s.keyCache
  hcacheOn : s'.cacheOn = s.cacheOn
  hframes : s'.snk.base.frames = s.snk.base.frames
  hpending : s'.snk.base.pending = s.snk.base.pending
  hstack : s'.snk.base.refs.stack = s.snk.base.refs.stack
  hroot : s'.snk.base.refs.root = s.snk.base.refs.root
  hstackPtr : s'.snk.stackPtr = s.snk.stackPtr
  hcachePtr : s'.snk.cachePtr = s.snk.cachePtr
  hcacheElem : s'.snk.cacheElemSize = s.snk.cacheElemSize
  hrecvKey : s'.snk.base.keyCache = s.snk.base.keyCache
  honHeap : s'.snk.base.onHeap = s.snk.base.onHeap
  hstackCap : s'.snk.base.stackCap = s.snk.base.stackCap
  hscratch : s'.snk.base.scratch = s.snk.base.scratch
  hcacheEnabled : s'.snk.base.cacheEnabled = s.snk.base.cacheEnabled
  hrefsCache : s'.snk.base.refs.cache = s.snk.base.refs.cache
  hinvEq : s'.snk.base.refs.inv = s.snk.base.refs.inv.alloc o (.str st)
  herr : o ∉ s'.snk.base.refs.inv.errRefs
  hslack : s'.snk.trackedOccurs o + 1 ≤ s'.snk.base.refs.inv.owned.occurs o
  hkcFresh : o ∉ s'.keyCache.ids
  howned0 : s.snk.base.refs.inv.owned.occurs o = 0
  hliveObj : s'.snk.base.refs.inv.heap.live o = true

private theorem ws_newAscii_rec {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (hinv : ParserInv sampleSingletons s)
    (h : ParserNewAsciiStringOk sampleSingletons dictEnv s s' bytes o) :
    ∃ st : PyStr,
      wsCtorFacts sampleSingletons s s' o st ∧
      st.codePoints = bytes.map (fun b => b.toNat) := by
  unfold ParserNewAsciiStringOk at h
  rcases h with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound, hcell,
    hms, himg, hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  have hpre := unicodeNewSuccess_push_pre hinv hsucc hrecv hkc
  have hlive0 : s.snk.base.refs.inv.heap.live o = false := by
    unfold Heap.live
    rw [Heap.lookup_eq_none_of_not_mem_objects hsucc.freshHeap]
    rfl
  have hown0 : s.snk.base.refs.inv.owned.occurs o = 0 := by
    apply List.occurs_eq_zero_of_not_mem
    intro ho
    have hl := List.all_eq_true.mp hinv.dom.valid.1.1.2.2.1 o ho
    rw [hlive0] at hl
    cases hl
  have hlive1 : s'.snk.base.refs.inv.heap.live o = true := by
    rw [hsucc.state]
    unfold Heap.live
    rw [ws_alloc_lookup_self hsucc.freshHeap]
    rfl
  unfold ParserStringWriteImage at himg
  rcases himg with ⟨cell, hfreshcell, hmem, hmemwf, hother, hdoc, hn, hstor, hcont⟩
  unfold ParserStringReceiverFrame at hrecv
  rcases hrecv with ⟨hsp, hcp, hce, hsc, hoh, hcap, hcen, hroot, hstack,
    hcache, hpend, hkey⟩
  refine ⟨st, ?_, hcps⟩
  exact
    { pinv := hinv'
      cell := hcell
      hdoc := hdoc
      hn := hn
      hi := hi
      href := href
      hsaw := hsaw
      hkey := hkc
      hcacheOn := hco
      hframes := hframes
      hpending := hpend
      hstack := hstack
      hroot := hroot
      hstackPtr := hsp
      hcachePtr := hcp
      hcacheElem := hce
      hrecvKey := hkey
      honHeap := hoh
      hstackCap := hcap
      hscratch := hsc
      hcacheEnabled := hcen
      hrefsCache := hcache
      hinvEq := hsucc.state
      herr := hpre.1
      hslack := hpre.2.1
      hkcFresh := hpre.2.2
      howned0 := hown0
      hliveObj := hlive1 }

private theorem ws_newUnicodeKnown_rec {s s' : ParserState} {bytes : List UInt8}
    {nchars maxchar : Nat} {o : ObjId}
    (hinv : ParserInv sampleSingletons s)
    (h : ParserNewUnicodeKnownOk sampleSingletons dictEnv s s' bytes nchars maxchar o) :
    ∃ (st : PyStr) (cs : List Nat),
      wsCtorFacts sampleSingletons s s' o st ∧
      ModelFused.decodeBody (ByteString.literal bytes) 0 bytes.length = some cs ∧
      st.codePoints = cs := by
  unfold ParserNewUnicodeKnownOk at h
  rcases h with ⟨r, out, st, cs, hsucc, hr, hdec, hnc, hmax, hmaxle,
    hbound, hkind, hcps, hcplen, hcell, hms, himg, hinv', hi, href, hsaw,
    hkc, hco, hframes, hrecv⟩
  have hpre := unicodeNewSuccess_push_pre hinv hsucc hrecv hkc
  have hlive0 : s.snk.base.refs.inv.heap.live o = false := by
    unfold Heap.live
    rw [Heap.lookup_eq_none_of_not_mem_objects hsucc.freshHeap]
    rfl
  have hown0 : s.snk.base.refs.inv.owned.occurs o = 0 := by
    apply List.occurs_eq_zero_of_not_mem
    intro ho
    have hl := List.all_eq_true.mp hinv.dom.valid.1.1.2.2.1 o ho
    rw [hlive0] at hl
    cases hl
  have hlive1 : s'.snk.base.refs.inv.heap.live o = true := by
    rw [hsucc.state]
    unfold Heap.live
    rw [ws_alloc_lookup_self hsucc.freshHeap]
    rfl
  unfold ParserStringWriteImage at himg
  rcases himg with ⟨cell, hfreshcell, hmem, hmemwf, hother, hdoc, hn, hstor, hcont⟩
  unfold ParserStringReceiverFrame at hrecv
  rcases hrecv with ⟨hsp, hcp, hce, hsc, hoh, hcap, hcen, hroot, hstack,
    hcache, hpend, hkey⟩
  refine ⟨st, cs, ?_, hdec, hcps⟩
  exact
    { pinv := hinv'
      cell := hcell
      hdoc := hdoc
      hn := hn
      hi := hi
      href := href
      hsaw := hsaw
      hkey := hkc
      hcacheOn := hco
      hframes := hframes
      hpending := hpend
      hstack := hstack
      hroot := hroot
      hstackPtr := hsp
      hcachePtr := hcp
      hcacheElem := hce
      hrecvKey := hkey
      honHeap := hoh
      hstackCap := hcap
      hscratch := hsc
      hcacheEnabled := hcen
      hrefsCache := hcache
      hinvEq := hsucc.state
      herr := hpre.1
      hslack := hpre.2.1
      hkcFresh := hpre.2.2
      howned0 := hown0
      hliveObj := hlive1 }

private theorem ws_newUnicodeFromCodes_rec {s s' : ParserState} {codes : List Nat}
    {nchars maxchar : Nat} {o : ObjId}
    (hinv : ParserInv sampleSingletons s)
    (h : ParserNewUnicodeFromCodesOk sampleSingletons dictEnv s s' codes nchars maxchar o) :
    ∃ st : PyStr,
      wsCtorFacts sampleSingletons s s' o st ∧ st.codePoints = codes := by
  unfold ParserNewUnicodeFromCodesOk at h
  rcases h with ⟨codesPtr, mCode, r, out, st, hsucc, hr, hclen, hcplen,
    hvals, hcps, hkind, hmax, hw, hqne, hread, hmcode, hcells, hcell,
    hms, himg, hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  have hpre := unicodeNewSuccess_push_pre hinv hsucc hrecv hkc
  have hlive0 : s.snk.base.refs.inv.heap.live o = false := by
    unfold Heap.live
    rw [Heap.lookup_eq_none_of_not_mem_objects hsucc.freshHeap]
    rfl
  have hown0 : s.snk.base.refs.inv.owned.occurs o = 0 := by
    apply List.occurs_eq_zero_of_not_mem
    intro ho
    have hl := List.all_eq_true.mp hinv.dom.valid.1.1.2.2.1 o ho
    rw [hlive0] at hl
    cases hl
  have hlive1 : s'.snk.base.refs.inv.heap.live o = true := by
    rw [hsucc.state]
    unfold Heap.live
    rw [ws_alloc_lookup_self hsucc.freshHeap]
    rfl
  unfold ParserStringWriteImage at himg
  rcases himg with ⟨cell, hfreshcell, hmem, hmemwf, hother, hdoc, hn, hstor, hcont⟩
  unfold ParserStringReceiverFrame at hrecv
  rcases hrecv with ⟨hsp, hcp, hce, hsc, hoh, hcap, hcen, hroot, hstack,
    hcache, hpend, hkey⟩
  refine ⟨st, ?_, hcps⟩
  exact
    { pinv := hinv'
      cell := hcell
      hdoc := hdoc
      hn := hn
      hi := hi
      href := href
      hsaw := hsaw
      hkey := hkc
      hcacheOn := hco
      hframes := hframes
      hpending := hpend
      hstack := hstack
      hroot := hroot
      hstackPtr := hsp
      hcachePtr := hcp
      hcacheElem := hce
      hrecvKey := hkey
      honHeap := hoh
      hstackCap := hcap
      hscratch := hsc
      hcacheEnabled := hcen
      hrefsCache := hcache
      hinvEq := hsucc.state
      herr := hpre.1
      hslack := hpre.2.1
      hkcFresh := hpre.2.2
      howned0 := hown0
      hliveObj := hlive1 }

/-! ## Key-cache list helpers for the ASCII cache-store path -/

private theorem ws_filterMap_cons_none (l : List (Option ObjId)) :
    (none :: l).filterMap id = l.filterMap id := rfl

private theorem ws_replicate_none_filterMap (n : Nat) :
    (List.replicate n (none : Option ObjId)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show List.replicate (n + 1) (none : Option ObjId) =
        none :: List.replicate n none from rfl, ws_filterMap_cons_none, ih]

private theorem ws_filterMap_setAt_replicate_none (n b : Nat) (obj : ObjId) :
    (keyCacheSetAt (List.replicate n (none : Option ObjId)) b (some obj)).filterMap id =
      if b < n then [obj] else [] := by
  induction n generalizing b with
  | zero =>
      have hb : ¬ b < 0 := by omega
      simp [List.replicate, keyCacheSetAt, hb]
  | succ n ih =>
      cases b with
      | zero =>
          simp [List.replicate, keyCacheSetAt, ws_replicate_none_filterMap]
      | succ k =>
          rw [show List.replicate (n + 1) (none : Option ObjId) =
            none :: List.replicate n none from rfl]
          rw [show keyCacheSetAt (none :: List.replicate n none) (k + 1) (some obj) =
            none :: keyCacheSetAt (List.replicate n none) k (some obj) from rfl]
          rw [ws_filterMap_cons_none, ih k]
          by_cases hk : k < n
          · have hk' : k + 1 < n + 1 := Nat.succ_lt_succ hk
            simp [hk, hk']
          · have hk' : ¬ (k + 1 < n + 1) := by omega
            simp [hk, hk']

private theorem ws_filterMap_objId_replicate_empty (n : Nat) :
    (List.replicate n emptyKeyCacheSlot).filterMap KeyCacheSlot.objId = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show List.replicate (n + 1) emptyKeyCacheSlot =
        emptyKeyCacheSlot :: List.replicate n emptyKeyCacheSlot from rfl]
      have hnone : KeyCacheSlot.objId emptyKeyCacheSlot = none := rfl
      simp [hnone, ih]

private theorem ws_ids_cacheSetSingle_initial (obj : ObjId) :
    (keyCacheSetSingle (recordKeyCacheMiss initialKeyCache) 0x61 obj).ids = [obj] := by
  have htab : (recordKeyCacheMiss initialKeyCache).table =
      List.replicate keyCacheSlots emptyKeyCacheSlot := rfl
  have hsing : (recordKeyCacheMiss initialKeyCache).single =
      List.replicate keyCacheSingleLen (none : Option ObjId) := rfl
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds GlobalKeyCache.singleIds
    keyCacheSetSingle
  rw [htab, hsing]
  rw [ws_filterMap_objId_replicate_empty, ws_filterMap_setAt_replicate_none]
  have hlt : (0x61 : Nat) < keyCacheSingleLen := by decide
  rw [if_pos hlt]
  rfl

/-! ## DOM invariant under an invocation replacement -/

private theorem ws_domInv_invUpdate {S : Singletons} {m : Mem}
    {st : FusedDomState} {inv' : Invocation}
    (h : FusedDomInv S m st)
    (hms : Invocation.MultiSafe S inv')
    (hown : FusedRefs.OwnedBound { st.base.refs with inv := inv' })
    (hkeyNone : st.base.keyCache = none)
    (htracked : ∀ o,
      ({ st with base := { st.base with
          refs := { st.base.refs with inv := inv' } } } : FusedDomState).trackedOccurs o ≤
        inv'.owned.occurs o) :
    FusedDomInv S m
      { st with base := { st.base with
          refs := { st.base.refs with inv := inv' } } } := by
  refine ⟨h.wf, ?_, h.framesOrdered, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨hms, hown⟩
    · exact h.valid.2.1
    · exact h.valid.2.2.1
    · exact h.valid.2.2.2.1
    · exact h.valid.2.2.2.2.1
    · exact h.valid.2.2.2.2.2.1
    · intro kc hkc
      rw [hkeyNone] at hkc
      cases hkc
  · intro hon
    obtain ⟨hpos, p, hptr, hcell⟩ := h.heapStack hon
    exact ⟨hpos, p, hptr, hcell⟩
  · intro hon
    obtain ⟨hptr, hcap⟩ := h.inlineStack hon
    exact ⟨hptr, hcap⟩
  · exact h.cachePtrInv
  · exact h.refsCacheEmpty
  · exact htracked
  · exact h.stackCacheDistinct
  · exact h.stackScratchDistinct
  · exact h.cacheScratchDistinct

/-! ## ParserInv after the ASCII key-cache store -/

private theorem ws_parserInv_store_ascii {s : ParserState} {obj : ObjId}
    (hinv : ParserInv sampleSingletons s)
    (hfr : s.snk.base.frames = [])
    (hroot : s.snk.base.refs.root = some obj)
    (hstack : s.snk.base.refs.stack = [])
    (hstackPtr : s.snk.stackPtr = none)
    (hcachePtr : s.snk.cachePtr = none)
    (hkeyNone : s.snk.base.keyCache = none)
    (honHeap : s.snk.base.onHeap = false)
    (hstackCap : s.snk.base.stackCap = fusedInlineNodes)
    (hscratch : s.snk.base.scratch = ScratchState.empty)
    (hobjOwned : s.snk.base.refs.inv.owned.occurs obj = 1)
    (hk : s.keyCache = recordKeyCacheMiss initialKeyCache)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (herrObj : obj ∉ s.snk.base.refs.inv.errRefs) :
    let out := keyCacheStore s.keyCache s.snk.base.refs.inv [0x61] 1 obj
    let t : ParserState :=
      { s with
          keyCache := out.1,
          snk := { s.snk with
            base := { s.snk.base with
              refs := { s.snk.base.refs with inv := out.2 } } } }
    ParserInv sampleSingletons t ∧
      t.keyCache.single.getD 0x61 none = some obj ∧
      ParserRootSlot t.snk (some obj) := by
  intro out t
  have hOutDef : out =
      keyCacheStore (recordKeyCacheMiss initialKeyCache)
        s.snk.base.refs.inv [0x61] 1 obj := by
    dsimp only [out]
    rw [hk]
  have houtKc : out.1 =
      keyCacheSetSingle (recordKeyCacheMiss initialKeyCache) 0x61 obj := by
    rw [hOutDef]
    rfl
  have houtInv : out.2 = s.snk.base.refs.inv.retainCachedModel obj := by
    rw [hOutDef]
    rfl
  have hpost := keyCacheStore_contract (S := sampleSingletons) (kc := s.keyCache)
    (inv := s.snk.base.refs.inv) (bytes := [0x61]) (len := 1) (obj := obj)
    hinv.keyCacheValid (by decide) (fun _ _ => hlive) (fun _ _ => herrObj)
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨hvalid, hms, hen, hmiss, htd, hslen, htlen, hgate, henabled⟩
  have hkEnabled : s.keyCache.enabled = true := by
    rw [hk]
    decide
  have hlenMax : (1 : Nat) ≤ keyCacheMaxLen := by decide
  obtain ⟨_, _, hdedup, hnon⟩ := henabled hkEnabled hlenMax
  have hOldNone : keyCacheStoreOld s.keyCache [0x61] 1 = none := by
    rw [hk]
    decide
  have hnon' := hnon (by rw [hOldNone]; simp)
  obtain ⟨hown, _hshapeInv, _hshapeKc⟩ := hnon'
  have hownOut : ∀ x, out.2.owned.occurs x =
      s.snk.base.refs.inv.owned.occurs x + (if x = obj then 1 else 0) := by
    intro x
    have hx := hown x
    simpa [out, hOldNone, Nat.sub_zero] using hx
  have hsingle : out.1.single.getD 0x61 none = some obj := by
    rw [houtKc]
    unfold keyCacheSetSingle
    exact keyCacheSetAt_getD_self (recordKeyCacheMiss initialKeyCache).single
      (0x61 : Nat) (some obj) none (by decide)
  have hids : out.1.ids = [obj] := by
    rw [houtKc]
    exact ws_ids_cacheSetSingle_initial obj
  have htrackS : ∀ x, s.snk.trackedOccurs x = if x = obj then 1 else 0 := by
    intro x
    rw [parserDom_trackedOccurs_eq_components s.snk x]
    have hstackIds : s.snk.base.refs.stackIds = [] := by
      unfold FusedRefs.stackIds
      rw [hstack]
      rfl
    simp only [hstackIds, hroot, hkeyNone, parserDom_occurs_nil,
      parserDom_option_toList_occurs_some, Nat.zero_add]
    by_cases hx : x = obj
    · subst hx
      rfl
    · have hne : obj ≠ x := fun h => hx h.symm
      simp [hne, hx]
  have hidsOcc : ∀ x, out.1.ids.occurs x = if x = obj then 1 else 0 := by
    intro x
    rw [hids, parserDom_occurs_singleton]
    by_cases hx : x = obj
    · subst hx
      rfl
    · have hne : obj ≠ x := fun h => hx h.symm
      simp [hne, hx]
  have htrackT : ∀ x, t.snk.trackedOccurs x = if x = obj then 1 else 0 := by
    intro x
    have hEq : t.snk.trackedOccurs x = s.snk.trackedOccurs x := by
      apply parserDom_trackedOccurs_eq_of_stack_root_key
      · rfl
      · rfl
      · rfl
    rw [hEq, htrackS x]
  have hownT : ∀ x, t.snk.base.refs.inv.owned.occurs x =
      s.snk.base.refs.inv.owned.occurs x + (if x = obj then 1 else 0) := by
    intro x
    show out.2.owned.occurs x = _
    exact hownOut x
  have hownBound : FusedRefs.OwnedBound
      { s.snk.base.refs with inv := out.2 } := by
    unfold FusedRefs.OwnedBound
    intro x
    have hcache : ({ s.snk.base.refs with inv := out.2 } : FusedRefs).cache = [] := by
      simpa using hinv.dom.refsCacheEmpty
    have hstIds : ({ s.snk.base.refs with inv := out.2 } : FusedRefs).stackIds = [] := by
      unfold FusedRefs.stackIds
      simp [hstack]
    have hrootEq : ({ s.snk.base.refs with inv := out.2 } : FusedRefs).root = some obj := by
      simpa using hroot
    rw [hcache, hstIds, hrootEq]
    unfold rootOccurs
    simp only [parserDom_occurs_nil, parserDom_option_toList_occurs_some]
    rw [hownOut x]
    by_cases hx : x = obj
    · subst hx
      simp only [if_true, Nat.zero_add]
      omega
    · have hne : obj ≠ x := fun h => hx h.symm
      simp [hne, hx]
  have htrackedT : ∀ x, t.snk.trackedOccurs x ≤ out.2.owned.occurs x := by
    intro x
    rw [htrackT x, hownOut x]
    by_cases hx : x = obj
    · subst hx
      simp only [if_true]
      omega
    · have hne : obj ≠ x := fun h => hx h.symm
      simp [hne, hx]
  have hdomT := ws_domInv_invUpdate (S := sampleSingletons) (m := s.mem)
    hinv.dom hms hownBound hkeyNone htrackedT
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [t] using hinv.docShape
  · simpa [t] using hinv.cursorBound
  · simpa [t, ParserRefusalWellFormed] using hinv.refusalWellFormed
  · simpa [t] using hdomT
  · simpa [t] using hvalid
  · intro x
    have ht : t.snk.trackedOccurs x = if x = obj then 1 else 0 := htrackT x
    have hi : t.keyCache.ids.occurs x = if x = obj then 1 else 0 := by
      show out.1.ids.occurs x = _
      exact hidsOcc x
    have ho : t.snk.base.refs.inv.owned.occurs x =
        s.snk.base.refs.inv.owned.occurs x + (if x = obj then 1 else 0) := hownT x
    rw [ht, hi, ho]
    by_cases hx : x = obj
    · subst hx
      simp only [if_true]
      rw [hobjOwned]
      omega
    · have hne : obj ≠ x := fun h => hx h.symm
      simp [hne, hx]
  · simpa [t] using hsingle
  · show ParserRootSlot
      ({ s.snk with base := { s.snk.base with
          refs := { s.snk.base.refs with inv := out.2 } } } : FusedDomState) (some obj)
    unfold ParserRootSlot
    have hf : ({ s.snk with base := { s.snk.base with
        refs := { s.snk.base.refs with inv := out.2 } } } : FusedDomState).base.frames = [] := by
      simpa using hfr
    rw [hf]
    simpa using hroot

/-! ## Witness evaluations -/

private theorem ws_ascii_false :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
        (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink) false =
        .ok t ∧
      t.i = 3 ∧ t.sawHigh = false ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink).n ∧
      t.refusal = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink).refusal ∧
      t.cacheOn = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink).cacheOn ∧
      t.keyCache = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0 witnessRootSink).keyCache ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0x61]) := by
  let doc := ByteString.literal [0x22, 0x61, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  have hinv0 : ParserInv sampleSingletons s0 := ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsimple0 : wsSimpleState s0 := ws_witnessState_simple doc 0
  have hs0doc : s0.doc = doc := rfl
  have hs0n : s0.n = 3 := by simp [s0, doc, witnessState, ByteString.size_literal]
  have hs0frames : s0.snk.base.frames = [] := by
    simp [s0, witnessState, witnessRootSink, witnessSink]
  have hscan : parserStringScanSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 0 = .done s0 2 false false := rfl
  have hbody : parserBodyBytes s0 1 2 = [0x61] := by
    unfold parserBodyBytes
    rw [hs0doc, ByteString.toList_eq_data_toList, ByteString.data_toList_take,
      ByteString.data_toList_drop, ByteString.data_toList_literal]
    rfl
  have hbound : ∀ b ∈ ([0x61] : List UInt8), b.toNat ≤ 0x7F := by
    intro b hb
    have hb' : b = 0x61 := by simpa using hb
    subst hb'
    decide
  obtain ⟨s', o, hOk⟩ := ws_newAscii_exists (s := s0) hinv0 hsimple0 hbound
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewAsciiStringOk sampleSingletons dictEnv s0 s' [0x61] o := ⟨s', o, hOk⟩
  obtain ⟨p1, p2, hchoose, hp⟩ := psw_chooseEffectCall_of_exists hex
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii s0 [0x61] =
      .ok (p1, p2) := by
    unfold sourceStringEffects
    dsimp only
    exact hchoose
  rcases ws_newAscii_rec hinv0 hp with ⟨st, hrec, hstcp⟩
  have hstcp61 : st.codePoints = [0x61] := by
    rw [hstcp]
    rfl
  have hfr1 : p1.snk.base.frames = [] := by
    rw [hrec.hframes, hs0frames]
  have hpush : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt p1 (.ok p2) =
      ({ p1 with snk := p1.snk.setRoot (some p2) }, .ok ()) := by
    unfold sourceStringEffects
    dsimp only
    exact ws_pushRoot_call (A := m1Alloc) (E := dictEnv) (s := p1) (o := p2) hfr1
  let sPush : ParserState := { p1 with snk := p1.snk.setRoot (some p2) }
  let t : ParserState := { sPush with i := 3 }
  have hconstruct : parseStringPlainConstruct
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false false 2 1 1 [0x61] = .ok t := by
    unfold parseStringPlainConstruct
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    rw [hnew]
    dsimp only
    rw [hpush]
  have hpaf : parseStringPlainAfterFind
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false false 2 1 1 [0x61] = .ok t := by
    unfold parseStringPlainAfterFind
    dsimp only
    simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.not_false]
    exact hconstruct
  have hplain : parseStringPlainSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false 2 1 1 [0x61] = .ok t := by
    unfold parseStringPlainSource
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    exact hpaf
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false = .ok t := by
    unfold parseStringSource
    dsimp only
    rw [show s0.i = 0 from rfl, hscan]
    dsimp only
    simp [Bool.not_false, if_true, Nat.zero_add,
      show (2 : Nat) - (0 + 1) = 1 from rfl, hbody, hplain]
  have hprePush : p2 ∉ p1.snk.base.refs.inv.errRefs ∧
      p1.snk.trackedOccurs p2 + 1 ≤ p1.snk.base.refs.inv.owned.occurs p2 ∧
      p2 ∉ p1.keyCache.ids := ⟨hrec.herr, hrec.hslack, hrec.hkcFresh⟩
  have hpushFacts := ws_pushRoot_inv (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hrec.pinv hfr1 hprePush
  dsimp only at hpushFacts
  obtain ⟨hPinP, hdocP, hnP, hiP, hrefP, hsawP, hcoP, hkP, hmemP, hfrP,
    hinvP, hrootP, hslotP⟩ := hpushFacts
  have hsPushN : sPush.n = 3 := by
    change p1.n = 3
    rw [hrec.hn, hs0n]
  have hPinT : ParserInv sampleSingletons t := by
    show ParserInv sampleSingletons { sPush with i := 3 }
    exact parserInv_set_i hPinP (by rw [hsPushN]; omega)
  have htSaw : t.sawHigh = false := by
    change sPush.sawHigh = false
    rw [show sPush.sawHigh = p1.sawHigh from hsawP, hrec.hsaw]
    rfl
  have htdoc : t.doc = s0.doc := by
    change sPush.doc = s0.doc
    exact hdocP.trans hrec.hdoc
  have htn : t.n = s0.n := by
    change sPush.n = s0.n
    exact hnP.trans hrec.hn
  have htref : t.refusal = s0.refusal := by
    change sPush.refusal = s0.refusal
    exact hrefP.trans hrec.href
  have htco : t.cacheOn = s0.cacheOn := by
    change sPush.cacheOn = s0.cacheOn
    exact hcoP.trans hrec.hcacheOn
  have htk : t.keyCache = s0.keyCache := by
    change sPush.keyCache = s0.keyCache
    exact hkP.trans hrec.hkey
  refine ⟨t, some p2, hsource, rfl, htSaw, htdoc, htn, htref, htco, htk,
    hPinT, ?_, ?_⟩
  · show ParserRootSlot t.snk (some p2)
    exact hslotP
  · show ParserValueDenotes sampleSingletons t.mem t.snk (some p2) (.string [0x61])
    refine ParserValueDenotes.string p2 st [0x61] ?_ hstcp61
    simpa [t, sPush, FusedDomState.setRoot] using hrec.cell

private theorem ws_cellIs_retain {inv : Invocation} {o : ObjId} {k : PyObject}
    (h : CellIs inv o k) : CellIs (inv.retainCachedModel o) o k := by
  rcases h with ⟨c, hlook, hobj⟩
  unfold Invocation.retainCachedModel
  rw [hlook]
  by_cases himm : c.immortal = true
  · simp [himm]
    exact ⟨c, hlook, hobj⟩
  · simp [himm]
    refine ⟨{ c with refcnt := c.refcnt + 1 }, ?_, hobj⟩
    unfold Invocation.acquire Heap.incRef
    rw [Heap.lookup_modify_self, hlook]
    rfl

private theorem ws_keyCacheLookup_initial_61 :
    keyCacheLookup initialKeyCache [0x61] 1 =
      (none, recordKeyCacheMiss initialKeyCache) := by
  apply keyCacheLookup_single_miss (kc := initialKeyCache)
    (bytes := [0x61]) (b := 0x61) (rest := [])
    (hen := rfl) (hbytes := rfl) (hb := by decide)
  unfold initialKeyCache keyCacheSingleLen
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  have hlt : (0x61 : UInt8).toNat < 128 := by decide
  simp [hlt]

private theorem ws_rememberKey_self {s : ParserState} {obj : ObjId}
    (hce : s.snk.cacheElemSize = 0)
    (hkeyNone : s.snk.base.keyCache = none)
    (hcen : s.snk.base.cacheEnabled = true) :
    (sourceStringEffects sampleSingletons m1Alloc dictEnv).rememberKey s
      [0x61] 1 obj = s := by
  unfold sourceStringEffects parserRememberKeyInv
  dsimp only
  unfold FusedRememberKeyDenotes FusedKeyCacheDenotes
  dsimp only
  have hlen : ¬ keyCacheMaxKey < 1 := by
    unfold keyCacheMaxKey
    decide
  simp [hce, hkeyNone, hcen, hlen, sliceAlloc]
  rw [← hce]

private theorem ws_ascii_true_ok :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
            witnessRootSink) true = .ok t ∧
      t.i = 3 ∧ t.sawHigh = false ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
        witnessRootSink).n ∧
      t.refusal = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
        witnessRootSink).refusal ∧
      t.cacheOn = (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
        witnessRootSink).cacheOn ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0x61]) ∧
      (∀ o, slot = some o →
        t.keyCache.single.getD 0x61 none = some o) := by
  let doc := ByteString.literal [0x22, 0x61, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsimple0 : wsSimpleState s0 := ws_witnessState_simple doc 0
  have hs0n : s0.n = 3 := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 0 = .done s0 2 false false := rfl
  have hbody : parserBodyBytes s0 1 2 = [0x61] := by
    unfold parserBodyBytes
    rw [show s0.doc = doc from rfl,
      ByteString.toList_eq_data_toList, ByteString.data_toList_take,
      ByteString.data_toList_drop, ByteString.data_toList_literal]
    rfl
  have hbound : ∀ b ∈ ([0x61] : List UInt8), b.toNat ≤ 0x7F := by
    intro b hb
    have hb' : b = 0x61 := by simpa using hb
    subst hb'
    decide
  have hcacheable :
      (if true then
        decide ((2 - (0 + 1) : Nat) ≤ keyCacheMaxKey) &&
          parserCacheUsable s0
      else false) = true := by
    simp [parserCacheUsable, FusedCacheUsableDenote, s0, witnessState,
      witnessRootSink, witnessSink, keyCacheMaxKey]
  have hfindKey : FusedFindKeyDenotes s0.snk.base [0x61] 1 =
      (none, s0.snk.base) := by
    unfold FusedFindKeyDenotes
    simp [s0, witnessState, witnessRootSink, witnessSink, keyCacheMaxKey]
  let sA : ParserState :=
    { s0 with keyCache := recordKeyCacheMiss initialKeyCache }
  have hlookupInv : keyCacheLookupInv s0 [0x61] 1 = (none, sA) := by
    unfold keyCacheLookupInv
    dsimp only
    rw [show s0.keyCache = initialKeyCache from rfl,
      ws_keyCacheLookup_initial_61]
  have hkl : (sourceStringEffects sampleSingletons m1Alloc dictEnv).cacheLookup
      s0 [0x61] 1 = (none, sA) := by
    unfold sourceStringEffects
    dsimp only
    exact hlookupInv
  have hinvA : ParserInv sampleSingletons sA := by
    have hcontr := keyCacheLookupInv_contract (S := sampleSingletons)
      (s := s0) hinv0 [0x61] 1 (by decide)
    dsimp only at hcontr
    rw [hlookupInv] at hcontr
    exact hcontr.1
  have hsimpleA : wsSimpleState sA := by
    rcases hsimple0 with ⟨hm, hs⟩
    exact ⟨hm, hs⟩
  obtain ⟨s', o, hOk⟩ := ws_newAscii_exists (s := sA) hinvA hsimpleA hbound
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewAsciiStringOk sampleSingletons dictEnv sA s' [0x61] o :=
    ⟨s', o, hOk⟩
  obtain ⟨p1, p2, hchoose, hp⟩ := psw_chooseEffectCall_of_exists hex
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii
      sA [0x61] = .ok (p1, p2) := by
    unfold sourceStringEffects
    dsimp only
    exact hchoose
  rcases ws_newAscii_rec hinvA hp with ⟨st, hrec, hstcp⟩
  have hstcp61 : st.codePoints = [0x61] := by
    rw [hstcp]
    rfl
  have hfr1 : p1.snk.base.frames = [] := by
    simpa [hrec.hframes, sA, s0, witnessState, witnessRootSink,
      witnessSink] using hrec.hframes
  have hpush : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
      p1 (.ok p2) =
      ({ p1 with snk := p1.snk.setRoot (some p2) }, .ok ()) := by
    unfold sourceStringEffects
    dsimp only
    exact ws_pushRoot_call (A := m1Alloc) (E := dictEnv) (s := p1) (o := p2)
      hfr1
  let sPush : ParserState := { p1 with snk := p1.snk.setRoot (some p2) }
  let out := keyCacheStore sPush.keyCache sPush.snk.base.refs.inv [0x61] 1 p2
  let t0 : ParserState :=
    { sPush with
        keyCache := out.1,
        snk := { sPush.snk with base :=
          { sPush.snk.base with
            refs := { sPush.snk.base.refs with inv := out.2 } } } }
  let t : ParserState := { t0 with i := 3 }
  have hce1 : p1.snk.cacheElemSize = 0 := by
    rw [hrec.hcacheElem]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hcePush : sPush.snk.cacheElemSize = 0 := by
    simpa [sPush, FusedDomState.setRoot] using hce1
  have hkey1 : p1.snk.base.keyCache = none := by
    rw [hrec.hrecvKey]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hkeyNonePush : sPush.snk.base.keyCache = none := by
    simpa [sPush, FusedDomState.setRoot] using hkey1
  have hcen1 : p1.snk.base.cacheEnabled = true := by
    rw [hrec.hcacheEnabled]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hcenPush : sPush.snk.base.cacheEnabled = true := by
    simpa [sPush, FusedDomState.setRoot] using hcen1
  have hrem : (sourceStringEffects sampleSingletons m1Alloc dictEnv).rememberKey
      sPush [0x61] 1 p2 = sPush :=
    ws_rememberKey_self (s := sPush) hcePush hkeyNonePush hcenPush
  have hremExp : (sourceStringEffects sampleSingletons m1Alloc dictEnv).rememberKey
      ({ doc := p1.doc, n := p1.n, i := p1.i,
         snk := p1.snk.setRoot (some p2), mem := p1.mem,
         sawHigh := p1.sawHigh, refusal := p1.refusal,
         cacheOn := p1.cacheOn, keyCache := p1.keyCache } : ParserState)
      [0x61] 1 p2 =
      ({ doc := p1.doc, n := p1.n, i := p1.i,
         snk := p1.snk.setRoot (some p2), mem := p1.mem,
         sawHigh := p1.sawHigh, refusal := p1.refusal,
         cacheOn := p1.cacheOn, keyCache := p1.keyCache } : ParserState) :=
    hrem
  have hprePush : p2 ∉ p1.snk.base.refs.inv.errRefs ∧
      p1.snk.trackedOccurs p2 + 1 ≤
        p1.snk.base.refs.inv.owned.occurs p2 ∧
      p2 ∉ p1.keyCache.ids :=
    ⟨hrec.herr, hrec.hslack, hrec.hkcFresh⟩
  have hpushFacts := ws_pushRoot_inv (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hrec.pinv hfr1 hprePush
  dsimp only at hpushFacts
  obtain ⟨hPinP, hdocP, hnP, hiP, hrefP, hsawP, hcoP, hkP, hmemP, hfrP,
    hinvP, hrootP, hslotP⟩ := hpushFacts
  have hfrPush : sPush.snk.base.frames = [] := by
    simpa [sPush, FusedDomState.setRoot] using hfr1
  have hrootPush : sPush.snk.base.refs.root = some p2 := by
    simp [sPush, FusedDomState.setRoot]
  have hstack1 : p1.snk.base.refs.stack = [] := by
    rw [hrec.hstack]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hstackPush : sPush.snk.base.refs.stack = [] := by
    simpa [sPush, FusedDomState.setRoot] using hstack1
  have hstackPtr1 : p1.snk.stackPtr = none := by
    rw [hrec.hstackPtr]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hstackPtrPush : sPush.snk.stackPtr = none := by
    simpa [sPush, FusedDomState.setRoot] using hstackPtr1
  have hcachePtr1 : p1.snk.cachePtr = none := by
    rw [hrec.hcachePtr]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hcachePtrPush : sPush.snk.cachePtr = none := by
    simpa [sPush, FusedDomState.setRoot] using hcachePtr1
  have honHeap1 : p1.snk.base.onHeap = false := by
    rw [hrec.honHeap]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have honHeapPush : sPush.snk.base.onHeap = false := by
    simpa [sPush, FusedDomState.setRoot] using honHeap1
  have hstackCap1 : p1.snk.base.stackCap = fusedInlineNodes := by
    rw [hrec.hstackCap]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hstackCapPush : sPush.snk.base.stackCap = fusedInlineNodes := by
    simpa [sPush, FusedDomState.setRoot] using hstackCap1
  have hscratch1 : p1.snk.base.scratch = ScratchState.empty := by
    rw [hrec.hscratch]
    simp [sA, s0, witnessState, witnessRootSink, witnessSink]
  have hscratchPush : sPush.snk.base.scratch = ScratchState.empty := by
    simpa [sPush, FusedDomState.setRoot] using hscratch1
  have hownPush : sPush.snk.base.refs.inv.owned.occurs p2 = 1 := by
    have hinvEq : sPush.snk.base.refs.inv =
        sA.snk.base.refs.inv.alloc p2 (.str st) := by
      show p1.snk.base.refs.inv = _
      exact hrec.hinvEq
    rw [show sPush.snk.base.refs.inv.owned.occurs p2 =
        (sA.snk.base.refs.inv.alloc p2 (.str st)).owned.occurs p2 from
      congrArg (fun inv => inv.owned.occurs p2) hinvEq]
    change (p2 :: sA.snk.base.refs.inv.owned).occurs p2 = 1
    rw [List.occurs_cons]
    simp [hrec.howned0]
  have hkPush : sPush.keyCache = recordKeyCacheMiss initialKeyCache := by
    show p1.keyCache = recordKeyCacheMiss initialKeyCache
    rw [hrec.hkey]
  have hlivePush : sPush.snk.base.refs.inv.heap.live p2 = true := by
    show p1.snk.base.refs.inv.heap.live p2 = true
    exact hrec.hliveObj
  have herrPush : p2 ∉ sPush.snk.base.refs.inv.errRefs := by
    show p2 ∉ p1.snk.base.refs.inv.errRefs
    exact hrec.herr
  have hstore := ws_parserInv_store_ascii (s := sPush) (obj := p2)
    hPinP hfrPush hrootPush hstackPush hstackPtrPush hcachePtrPush
    hkeyNonePush honHeapPush hstackCapPush hscratchPush hownPush hkPush
    hlivePush herrPush
  dsimp only at hstore
  obtain ⟨hInvT0, hSingleT0, hSlotT0⟩ := hstore
  have hconstruct : parseStringPlainConstruct
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      sA true true false 2 1 1 [0x61] = .ok t := by
    unfold parseStringPlainConstruct
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    rw [hnew]
    dsimp only
    rw [hpush]
    dsimp only
    have hlenMax : (1 : Nat) ≤ keyCacheMaxLen := by decide
    simp only [if_true, hremExp, hlenMax, out, t0, t]
    rfl
  have hpaf : parseStringPlainAfterFind
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 true true false 2 1 1 [0x61] = .ok t := by
    unfold parseStringPlainAfterFind
    dsimp only
    have hgate :
        (true && !false && decide ((1 : Nat) ≤ keyCacheMaxLen)) = true :=
      by decide
    rw [if_pos hgate]
    rw [hkl]
    exact hconstruct
  have hplain : parseStringPlainSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 true false 2 1 1 [0x61] = .ok t := by
    unfold parseStringPlainSource
    dsimp only
    rw [if_pos hcacheable]
    rw [hfindKey]
    exact hpaf
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 true =
      .ok t := by
    unfold parseStringSource
    dsimp only
    rw [show s0.i = 0 from rfl, hscan]
    dsimp only
    simp [Bool.not_false, if_true, Nat.zero_add,
      show (2 : Nat) - (0 + 1) = 1 from rfl, hbody]
    simpa using hplain
  have hsAn : sA.n = 3 := by simpa [sA] using hs0n
  have hsPushn : sPush.n = 3 := by
    change p1.n = 3
    rw [hrec.hn]
    exact hsAn
  have ht0n : t0.n = 3 := by
    change sPush.n = 3
    exact hsPushn
  have hPinT : ParserInv sampleSingletons t := by
    show ParserInv sampleSingletons { t0 with i := 3 }
    exact parserInv_set_i hInvT0 (by rw [ht0n]; decide)
  have htSaw : t.sawHigh = false := by
    change p1.sawHigh = false
    rw [hrec.hsaw]
    simp [sA, s0, witnessState]
  have htdoc : t.doc = s0.doc := by
    change p1.doc = s0.doc
    rw [hrec.hdoc]
  have htn : t.n = s0.n := by
    change p1.n = s0.n
    rw [hrec.hn]
  have htref : t.refusal = s0.refusal := by
    change p1.refusal = s0.refusal
    rw [hrec.href]
  have htco : t.cacheOn = s0.cacheOn := by
    change p1.cacheOn = s0.cacheOn
    rw [hrec.hcacheOn]
  have hcellPush : CellIs sPush.snk.base.refs.inv p2 (.str st) := by
    show CellIs p1.snk.base.refs.inv p2 (.str st)
    exact hrec.cell
  have houtInv : out.2 = sPush.snk.base.refs.inv.retainCachedModel p2 := by
    dsimp only [out]
    rw [hkPush]
    unfold keyCacheStore
    simp [recordKeyCacheMiss, initialKeyCache, keyCacheSingleLen,
      keyCacheMaxLen, keyCacheMissBudget, List.getD_eq_getElem?_getD,
      List.getElem?_replicate]
  have hcellOut : CellIs out.2 p2 (.str st) := by
    rw [houtInv]
    exact ws_cellIs_retain hcellPush
  have hcellT : CellIs t.snk.base.refs.inv p2 (.str st) := by
    simpa [t, t0] using hcellOut
  refine ⟨t, some p2, hsource, rfl, htSaw, htdoc, htn, htref, htco,
    hPinT, ?_, ?_, ?_⟩
  · show ParserRootSlot t.snk (some p2)
    simpa [t] using hSlotT0
  · exact ParserValueDenotes.string p2 st [0x61] hcellT hstcp61
  · intro o ho
    injection ho with hoEq
    subst hoEq
    simpa [t] using hSingleT0

private theorem ws_raw_high_ok :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
            witnessRootSink) false = .ok t ∧
      t.i = 4 ∧ t.sawHigh = true ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
        witnessRootSink).n ∧
      t.refusal = (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
        witnessRootSink).refusal ∧
      t.cacheOn = (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
        witnessRootSink).cacheOn ∧
      t.keyCache = (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
        witnessRootSink).keyCache ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0xE9]) := by
  let doc := ByteString.literal [0x22, 0xC3, 0xA9, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  let s1 : ParserState := { s0 with sawHigh := true }
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsimple0 : wsSimpleState s0 := ws_witnessState_simple doc 0
  have hs0n : s0.n = 4 := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 0 = .done s0 3 false true := rfl
  have hbody : parserBodyBytes s1 1 3 = [0xC3, 0xA9] := by
    unfold parserBodyBytes
    rw [show s1.doc = doc from rfl,
      ByteString.toList_eq_data_toList, ByteString.data_toList_take,
      ByteString.data_toList_drop, ByteString.data_toList_literal]
    rfl
  have hbody0 : parserBodyBytes s0 1 3 = [0xC3, 0xA9] := by
    unfold parserBodyBytes
    rw [show s0.doc = doc from rfl,
      ByteString.toList_eq_data_toList, ByteString.data_toList_take,
      ByteString.data_toList_drop, ByteString.data_toList_literal]
    rfl
  have hdecode : ModelFused.decodeBody s0.doc 1 3 = some [0xE9] := by
    decide
  have hbn : ModelFused.bodyNonchar s0.doc 1 3 = none := by
    change ModelFused.bodyNonchar
      (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 1 3 = none
    rw [ModelFused.bodyNonchar_eq_none_iff]
    simp [ByteString.toList_literal,
      Zjson.ParserProof.StringBytes.twScanFrom]
  have hmax : parserMaxCodePoint [0xE9] = 0xE9 := by decide
  have hinv1 : ParserInv sampleSingletons s1 := by
    simpa [s1] using parserInv_set_sawHigh (S := sampleSingletons) hinv0
  have hsimple1 : wsSimpleState s1 := by
    rcases hsimple0 with ⟨hm, hs⟩
    exact ⟨hm, hs⟩
  obtain ⟨s', o, hOk⟩ :=
    ws_newUnicodeKnown_E9_exists (s := s1) hinv1 hsimple1
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewUnicodeKnownOk sampleSingletons dictEnv s1 s'
        [0xC3, 0xA9] 1 0xE9 o :=
    ⟨s', o, hOk⟩
  obtain ⟨p1, p2, hchoose, hp⟩ := psw_chooseEffectCall_of_exists hex
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeKnown
      s1 [0xC3, 0xA9] 1 0xE9 = .ok (p1, p2) := by
    unfold sourceStringEffects
    dsimp only
    exact hchoose
  have hnewExp : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeKnown
      ({ doc := s0.doc, n := s0.n, i := s0.i, snk := s0.snk,
         mem := s0.mem, sawHigh := true, refusal := s0.refusal,
         cacheOn := s0.cacheOn, keyCache := s0.keyCache } : ParserState)
      [0xC3, 0xA9] 1 0xE9 = .ok (p1, p2) := hnew
  rcases ws_newUnicodeKnown_rec hinv1 hp with
    ⟨st, cs, hrec, hdecLit, hstcp⟩
  have hcsEq : cs = [0xE9] := by
    have hlit : ModelFused.decodeBody
        (ByteString.literal [0xC3, 0xA9]) 0 2 = some [0xE9] := by
      decide
    have hdecLit' : ModelFused.decodeBody
        (ByteString.literal [0xC3, 0xA9]) 0 2 = some cs := by
      simpa using hdecLit
    rw [hlit] at hdecLit'
    injection hdecLit' with hEq
    exact hEq.symm
  have hstcpEq : st.codePoints = [0xE9] := by
    rw [hstcp, hcsEq]
  have hfr1 : p1.snk.base.frames = [] := by
    simpa [s1, s0, witnessState, witnessRootSink, witnessSink]
      using hrec.hframes
  have hpush : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
      p1 (.ok p2) =
      ({ p1 with snk := p1.snk.setRoot (some p2) }, .ok ()) := by
    unfold sourceStringEffects
    dsimp only
    exact ws_pushRoot_call (A := m1Alloc) (E := dictEnv) (s := p1) (o := p2)
      hfr1
  let sPush : ParserState := { p1 with snk := p1.snk.setRoot (some p2) }
  let t : ParserState := { sPush with i := 4 }
  have hprePush : p2 ∉ p1.snk.base.refs.inv.errRefs ∧
      p1.snk.trackedOccurs p2 + 1 ≤
        p1.snk.base.refs.inv.owned.occurs p2 ∧
      p2 ∉ p1.keyCache.ids :=
    ⟨hrec.herr, hrec.hslack, hrec.hkcFresh⟩
  have hpushFacts := ws_pushRoot_inv (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hrec.pinv hfr1 hprePush
  dsimp only at hpushFacts
  obtain ⟨hPinP, hdocP, hnP, hiP, hrefP, hsawP, hcoP, hkP, hmemP, hfrP,
    hinvP, hrootP, hslotP⟩ := hpushFacts
  have hhigh : parseStringHighSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 1 3 false = .ok sPush := by
    unfold parseStringHighSource
    dsimp only
    rw [hdecode]
    dsimp only
    rw [hbn]
    dsimp only
    rw [hbody, hmax]
    simp only [List.length_singleton]
    rw [hnewExp]
    dsimp only
    rw [hpush]
    simp [Bool.false_eq_true, if_false]
    rfl
  have hconstruct : parseStringPlainConstruct
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false true 3 1 2 [0xC3, 0xA9] = .ok t := by
    unfold parseStringPlainConstruct
    dsimp only
    rw [if_pos (show (true : Bool) = true from rfl)]
    rw [hhigh]
  have hpaf : parseStringPlainAfterFind
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false true 3 1 2 [0xC3, 0xA9] = .ok t := by
    unfold parseStringPlainAfterFind
    dsimp only
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
    exact hconstruct
  have hplain : parseStringPlainSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false true 3 1 2 [0xC3, 0xA9] = .ok t := by
    unfold parseStringPlainSource
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    exact hpaf
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .ok t := by
    unfold parseStringSource
    dsimp only
    rw [show s0.i = 0 from rfl, hscan]
    dsimp only
    simp [Bool.not_false, if_true, Nat.zero_add,
      show (3 : Nat) - (0 + 1) = 2 from rfl, hbody0]
    simpa using hplain
  have hs1n : s1.n = 4 := by simpa [s1] using hs0n
  have hsPushn : sPush.n = 4 := by
    change p1.n = 4
    rw [hrec.hn]
    exact hs1n
  have hPinT : ParserInv sampleSingletons t := by
    show ParserInv sampleSingletons { sPush with i := 4 }
    exact parserInv_set_i hPinP (by rw [hsPushn]; decide)
  have htSaw : t.sawHigh = true := by
    change p1.sawHigh = true
    rw [hrec.hsaw]
  have htdoc : t.doc = s0.doc := by
    change p1.doc = s0.doc
    simpa [s1] using hrec.hdoc
  have htn : t.n = s0.n := by
    change p1.n = s0.n
    simpa [s1] using hrec.hn
  have htref : t.refusal = s0.refusal := by
    change p1.refusal = s0.refusal
    simpa [s1] using hrec.href
  have htco : t.cacheOn = s0.cacheOn := by
    change p1.cacheOn = s0.cacheOn
    simpa [s1] using hrec.hcacheOn
  have htk : t.keyCache = s0.keyCache := by
    change p1.keyCache = s0.keyCache
    simpa [s1] using hrec.hkey
  refine ⟨t, some p2, hsource, rfl, htSaw, htdoc, htn, htref, htco, htk,
    hPinT, ?_, ?_⟩
  · show ParserRootSlot t.snk (some p2)
    exact hslotP
  · show ParserValueDenotes sampleSingletons t.mem t.snk (some p2)
        (.string [0xE9])
    refine ParserValueDenotes.string p2 st [0xE9] ?_ hstcpEq
    simpa [t, sPush, FusedDomState.setRoot] using hrec.cell

private theorem ws_esc0041_ok :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState
            (ByteString.literal
              [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
            witnessRootSink) true = .ok t ∧
      t.i = 8 ∧ t.sawHigh = false ∧
      t.doc = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
        witnessRootSink).n ∧
      t.refusal = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
        witnessRootSink).refusal ∧
      t.cacheOn = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
        witnessRootSink).cacheOn ∧
      t.keyCache = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]) 0
        witnessRootSink).keyCache ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.string [0x41]) := by
  let doc := ByteString.literal
    [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsimple0 : wsSimpleState s0 := ws_witnessState_simple doc 0
  have hs0n : s0.n = 8 := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  have hd1 : parserDocByte s0 1 = 0x5C := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 1 = 0x5C
    decide
  have hd2 : parserDocByte s0 2 = 0x75 := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 2 = 0x75
    decide
  have hd7 : parserDocByte s0 7 = 0x22 := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 7 = 0x22
    decide
  have hhex : parserHex4At s0 3 = some 0x41 := by
    change parserHex4At (witnessState doc 0 witnessRootSink) 3 = some 0x41
    decide
  obtain ⟨s', o, hOk⟩ :=
    ws_newUnicodeFromCodes_0041_exists (s := s0) hinv0 hsimple0
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewUnicodeFromCodesOk sampleSingletons dictEnv s0 s'
        [0x41] 1 0 o := ⟨s', o, hOk⟩
  obtain ⟨p1, p2, hchoose, hp⟩ := psw_chooseEffectCall_of_exists hex
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeFromCodes
      s0 [0x41] 1 0 = .ok (p1, p2) := by
    unfold sourceStringEffects
    dsimp only
    exact hchoose
  rcases ws_newUnicodeFromCodes_rec hinv0 hp with ⟨st, hrec, hstcp⟩
  have hfr1 : p1.snk.base.frames = [] := by
    simpa [s0, witnessState, witnessRootSink, witnessSink]
      using hrec.hframes
  have hpush : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
      p1 (.ok p2) =
      ({ p1 with snk := p1.snk.setRoot (some p2) }, .ok ()) := by
    unfold sourceStringEffects
    dsimp only
    exact ws_pushRoot_call (A := m1Alloc) (E := dictEnv) (s := p1) (o := p2)
      hfr1
  let sPush : ParserState := { p1 with snk := p1.snk.setRoot (some p2) }
  let t : ParserState := { sPush with i := 8, sawHigh := false }
  have hp1saw : p1.sawHigh = false := by
    rw [hrec.hsaw]
    rfl
  have hfast : fastEscapedAux
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) 0
      (s0.n + 1) s0 1 0 0 [] false = .accepted t := by
    rw [hs0n]
    unfold fastEscapedAux
    dsimp only
    simp [hs0n, hd1, hd2, hhex, IsNoncharacter]
    unfold fastEscapedAux
    dsimp only
    simp [hs0n, hd7, hnew, hpush, hp1saw]
    rfl
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 0 = .accepted t := by
    have hfastSrc : fastEscapedSource
        (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 0 =
        .accepted t := by
      simpa [fastEscapedSource] using hfast
    unfold parserStringScanSource parserBlockScan parserTailScan
    dsimp only
    simp [hs0n, hd1, hfastSrc]
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 true =
      .ok t := by
    unfold parseStringSource
    dsimp only
    simp [show s0.i = 0 from rfl, hscan]
  have hprePush : p2 ∉ p1.snk.base.refs.inv.errRefs ∧
      p1.snk.trackedOccurs p2 + 1 ≤
        p1.snk.base.refs.inv.owned.occurs p2 ∧
      p2 ∉ p1.keyCache.ids :=
    ⟨hrec.herr, hrec.hslack, hrec.hkcFresh⟩
  have hpushFacts := ws_pushRoot_inv (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hrec.pinv hfr1 hprePush
  dsimp only at hpushFacts
  obtain ⟨hPinP, hdocP, hnP, hiP, hrefP, hsawP, hcoP, hkP, hmemP, hfrP,
    hinvP, hrootP, hslotP⟩ := hpushFacts
  have hsPushn : sPush.n = 8 := by
    change p1.n = 8
    rw [hrec.hn]
    exact hs0n
  have hsPushSaw : sPush.sawHigh = false := by
    show p1.sawHigh = false
    exact hp1saw
  have htEq : t = { sPush with i := 8 } := by
    simp [t, hsPushSaw]
  have hPinT : ParserInv sampleSingletons t := by
    rw [htEq]
    exact parserInv_set_i hPinP (by rw [hsPushn]; decide)
  have htdoc : t.doc = s0.doc := by
    change sPush.doc = s0.doc
    exact hdocP.trans hrec.hdoc
  have htn : t.n = s0.n := by
    change sPush.n = s0.n
    exact hnP.trans hrec.hn
  have htref : t.refusal = s0.refusal := by
    change sPush.refusal = s0.refusal
    exact hrefP.trans hrec.href
  have htco : t.cacheOn = s0.cacheOn := by
    change sPush.cacheOn = s0.cacheOn
    exact hcoP.trans hrec.hcacheOn
  have htk : t.keyCache = s0.keyCache := by
    change sPush.keyCache = s0.keyCache
    exact hkP.trans hrec.hkey
  refine ⟨t, some p2, hsource, rfl, rfl, htdoc, htn, htref, htco, htk,
    hPinT, ?_, ?_⟩
  · show ParserRootSlot t.snk (some p2)
    exact hslotP
  · show ParserValueDenotes sampleSingletons t.mem t.snk (some p2)
        (.string [0x41])
    exact ParserValueDenotes.string p2 st [0x41]
      (by simpa [t, sPush, FusedDomState.setRoot] using hrec.cell) hstcp

private theorem ws_sur_ok :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState
            (ByteString.literal
              [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75,
               0x44, 0x45, 0x30, 0x30, 0x22]) 0 witnessRootSink)
          false = .ok t ∧
      t.i = 14 ∧ t.sawHigh = false ∧
      t.doc = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75,
           0x44, 0x45, 0x30, 0x30, 0x22]) 0 witnessRootSink).doc ∧
      t.n = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75,
           0x44, 0x45, 0x30, 0x30, 0x22]) 0 witnessRootSink).n ∧
      t.refusal = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75,
           0x44, 0x45, 0x30, 0x30, 0x22]) 0 witnessRootSink).refusal ∧
      t.cacheOn = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75,
           0x44, 0x45, 0x30, 0x30, 0x22]) 0 witnessRootSink).cacheOn ∧
      t.keyCache = (witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75,
           0x44, 0x45, 0x30, 0x30, 0x22]) 0 witnessRootSink).keyCache ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.string [0x1F600]) := by
  let doc := ByteString.literal
    [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75,
     0x44, 0x45, 0x30, 0x30, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsimple0 : wsSimpleState s0 := ws_witnessState_simple doc 0
  have hs0n : s0.n = 14 := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  have hd1 : parserDocByte s0 1 = 0x5C := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 1 = 0x5C
    decide
  have hd2 : parserDocByte s0 2 = 0x75 := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 2 = 0x75
    decide
  have hd7 : parserDocByte s0 7 = 0x5C := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 7 = 0x5C
    decide
  have hd8 : parserDocByte s0 8 = 0x75 := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 8 = 0x75
    decide
  have hd13 : parserDocByte s0 13 = 0x22 := by
    change parserDocByte (witnessState doc 0 witnessRootSink) 13 = 0x22
    decide
  have hhex : parserHex4At s0 3 = some 0xD83D := by
    change parserHex4At (witnessState doc 0 witnessRootSink) 3 = some 0xD83D
    decide
  have hlo : parserHex4At s0 9 = some 0xDE00 := by
    change parserHex4At (witnessState doc 0 witnessRootSink) 9 = some 0xDE00
    decide
  obtain ⟨s', o, hOk⟩ :=
    ws_newUnicodeFromCodes_1F600_exists (s := s0) hinv0 hsimple0
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewUnicodeFromCodesOk sampleSingletons dictEnv s0 s'
        [0x1F600] 1 0x1F600 o := ⟨s', o, hOk⟩
  obtain ⟨p1, p2, hchoose, hp⟩ := psw_chooseEffectCall_of_exists hex
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newUnicodeFromCodes
      s0 [0x1F600] 1 0x1F600 = .ok (p1, p2) := by
    unfold sourceStringEffects
    dsimp only
    exact hchoose
  rcases ws_newUnicodeFromCodes_rec hinv0 hp with ⟨st, hrec, hstcp⟩
  have hfr1 : p1.snk.base.frames = [] := by
    simpa [s0, witnessState, witnessRootSink, witnessSink]
      using hrec.hframes
  have hpush : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
      p1 (.ok p2) =
      ({ p1 with snk := p1.snk.setRoot (some p2) }, .ok ()) := by
    unfold sourceStringEffects
    dsimp only
    exact ws_pushRoot_call (A := m1Alloc) (E := dictEnv) (s := p1) (o := p2)
      hfr1
  let sPush : ParserState := { p1 with snk := p1.snk.setRoot (some p2) }
  let t : ParserState := { sPush with i := 14, sawHigh := false }
  have hp1saw : p1.sawHigh = false := by
    rw [hrec.hsaw]
    rfl
  have hfast : fastEscapedAux
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) 0
      (s0.n + 1) s0 1 0 0 [] false = .accepted t := by
    rw [hs0n]
    unfold fastEscapedAux
    dsimp only
    simp [hs0n, hd1, hd2, hd7, hd8, hhex, hlo, IsNoncharacter]
    unfold fastEscapedAux
    dsimp only
    simp [hs0n, hd13, hnew, hpush, hp1saw]
    rfl
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 0 = .accepted t := by
    have hfastSrc : fastEscapedSource
        (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 0 =
        .accepted t := by
      simpa [fastEscapedSource] using hfast
    unfold parserStringScanSource parserBlockScan parserTailScan
    dsimp only
    simp [hs0n, hd1, hfastSrc]
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .ok t := by
    unfold parseStringSource
    dsimp only
    simp [show s0.i = 0 from rfl, hscan]
  have hprePush : p2 ∉ p1.snk.base.refs.inv.errRefs ∧
      p1.snk.trackedOccurs p2 + 1 ≤
        p1.snk.base.refs.inv.owned.occurs p2 ∧
      p2 ∉ p1.keyCache.ids :=
    ⟨hrec.herr, hrec.hslack, hrec.hkcFresh⟩
  have hpushFacts := ws_pushRoot_inv (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hrec.pinv hfr1 hprePush
  dsimp only at hpushFacts
  obtain ⟨hPinP, hdocP, hnP, hiP, hrefP, hsawP, hcoP, hkP, hmemP, hfrP,
    hinvP, hrootP, hslotP⟩ := hpushFacts
  have hsPushn : sPush.n = 14 := by
    change p1.n = 14
    rw [hrec.hn]
    exact hs0n
  have hsPushSaw : sPush.sawHigh = false := by
    show p1.sawHigh = false
    exact hp1saw
  have htEq : t = { sPush with i := 14 } := by
    simp [t, hsPushSaw]
  have hPinT : ParserInv sampleSingletons t := by
    rw [htEq]
    exact parserInv_set_i hPinP (by rw [hsPushn]; decide)
  have htdoc : t.doc = s0.doc := by
    change sPush.doc = s0.doc
    exact hdocP.trans hrec.hdoc
  have htn : t.n = s0.n := by
    change sPush.n = s0.n
    exact hnP.trans hrec.hn
  have htref : t.refusal = s0.refusal := by
    change sPush.refusal = s0.refusal
    exact hrefP.trans hrec.href
  have htco : t.cacheOn = s0.cacheOn := by
    change sPush.cacheOn = s0.cacheOn
    exact hcoP.trans hrec.hcacheOn
  have htk : t.keyCache = s0.keyCache := by
    change sPush.keyCache = s0.keyCache
    exact hkP.trans hrec.hkey
  refine ⟨t, some p2, hsource, rfl, rfl, htdoc, htn, htref, htco, htk,
    hPinT, ?_, ?_⟩
  · show ParserRootSlot t.snk (some p2)
    exact hslotP
  · show ParserValueDenotes sampleSingletons t.mem t.snk (some p2)
        (.string [0x1F600])
    exact ParserValueDenotes.string p2 st [0x1F600]
      (by simpa [t, sPush, FusedDomState.setRoot] using hrec.cell) hstcp

private theorem ws_ctl_refused :
    ∃ t : ParserState,
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0x01, 0x22]) 0
            witnessRootSink) false = .error t .refused ∧
      t.i = 0 ∧ t.refusal.reason = sinkReasonControlCharacter ∧
      t.refusal.offset = 1 ∧ t.refusal.depth = false ∧
      t.sawHigh = false ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0x01, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0x01, 0x22]) 0
        witnessRootSink).n ∧
      ParserInv sampleSingletons t := by
  let doc := ByteString.literal [0x22, 0x01, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  let t : ParserState :=
    { s0 with refusal :=
      { reason := sinkReasonControlCharacter, offset := 1, depth := false } }
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error t .refused := by
    change parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error { s0 with refusal :=
        { reason := sinkReasonControlCharacter, offset := 1,
          depth := false } } .refused
    rfl
  have hoff : 1 ≤ s0.n := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  refine ⟨t, hsource, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact parserInv_set_refusal (S := sampleSingletons) hinv0 hoff
    (by intro h; cases h)

private theorem ws_badesc_refused :
    ∃ t : ParserState,
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0x5C, 0x78, 0x22]) 0
            witnessRootSink) false = .error t .refused ∧
      t.i = 0 ∧ t.refusal.reason = sinkReasonBadEscape ∧
      t.refusal.offset = 1 ∧ t.refusal.depth = false ∧
      t.sawHigh = false ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0x5C, 0x78, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0x5C, 0x78, 0x22]) 0
        witnessRootSink).n ∧
      ParserInv sampleSingletons t := by
  let doc := ByteString.literal [0x22, 0x5C, 0x78, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  let t : ParserState :=
    { s0 with refusal :=
      { reason := sinkReasonBadEscape, offset := 1, depth := false } }
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error t .refused := by
    change parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error { s0 with refusal :=
        { reason := sinkReasonBadEscape, offset := 1, depth := false } }
        .refused
    rfl
  have hoff : 1 ≤ s0.n := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  refine ⟨t, hsource, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact parserInv_set_refusal (S := sampleSingletons) hinv0 hoff
    (by intro h; cases h)

private theorem ws_utf8_refused :
    ∃ t : ParserState,
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0xC3, 0x22]) 0
            witnessRootSink) false = .error t .refused ∧
      t.i = 0 ∧ t.refusal.reason = sinkReasonBadUtf8 ∧
      t.refusal.offset = 3 ∧ t.refusal.depth = false ∧
      t.sawHigh = true ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0xC3, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0xC3, 0x22]) 0
        witnessRootSink).n ∧
      ParserInv sampleSingletons t := by
  let doc := ByteString.literal [0x22, 0xC3, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  let t : ParserState :=
    { s0 with sawHigh := true, refusal :=
      { reason := sinkReasonBadUtf8, offset := 3, depth := false } }
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error t .refused := by
    change parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error { s0 with sawHigh := true, refusal :=
        { reason := sinkReasonBadUtf8, offset := 3, depth := false } }
        .refused
    rfl
  have hoff : 3 ≤ ({ s0 with sawHigh := true } : ParserState).n := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  refine ⟨t, hsource, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact parserInv_set_refusal (S := sampleSingletons)
    (parserInv_set_sawHigh (S := sampleSingletons) hinv0) hoff
    (by intro h; cases h)

private theorem ws_end_refused :
    ∃ t : ParserState,
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0x61]) 0
            witnessRootSink) false = .error t .refused ∧
      t.i = 0 ∧ t.refusal.reason = sinkReasonUnexpectedEnd ∧
      t.refusal.offset = 0 ∧ t.refusal.depth = false ∧
      t.sawHigh = false ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0x61]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0x61]) 0
        witnessRootSink).n ∧
      ParserInv sampleSingletons t := by
  let doc := ByteString.literal [0x22, 0x61]
  let s0 := witnessState doc 0 witnessRootSink
  let t : ParserState :=
    { s0 with refusal :=
      { reason := sinkReasonUnexpectedEnd, offset := 0, depth := false } }
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error t .refused := by
    change parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error { s0 with refusal :=
        { reason := sinkReasonUnexpectedEnd, offset := 0, depth := false } }
        .refused
    rfl
  have hoff : 0 ≤ s0.n := by
    simp [s0, doc, witnessState, ByteString.size_literal]
  refine ⟨t, hsource, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact parserInv_set_refusal (S := sampleSingletons) hinv0 hoff
    (by intro h; cases h)

private theorem ws_nonchar_refused :
    ∃ t : ParserState,
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0xEF, 0xBF, 0xBE, 0x22]) 0
            witnessRootSink) false = .error t .refused ∧
      t.i = 0 ∧ t.refusal.reason = sinkReasonNoncharacter ∧
      t.refusal.offset = 1 ∧ t.refusal.depth = false ∧
      t.sawHigh = true ∧
      t.doc = (witnessState
        (ByteString.literal [0x22, 0xEF, 0xBF, 0xBE, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState
        (ByteString.literal [0x22, 0xEF, 0xBF, 0xBE, 0x22]) 0
        witnessRootSink).n ∧
      ParserInv sampleSingletons t := by
  let doc := ByteString.literal [0x22, 0xEF, 0xBF, 0xBE, 0x22]
  let s0 := witnessState doc 0 witnessRootSink
  let s1 : ParserState := { s0 with sawHigh := true }
  let t : ParserState :=
    { s1 with refusal :=
      { reason := sinkReasonNoncharacter, offset := 1, depth := false } }
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hdecode : ModelFused.decodeBody s0.doc 1 4 = some [0xFFFE] := by
    change ModelFused.decodeBody doc 1 4 = some [0xFFFE]
    decide
  have hbn : ModelFused.bodyNonchar s0.doc 1 4 = some 1 := by
    change ModelFused.bodyNonchar doc 1 4 = some 1
    decide +kernel
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 0 = .done s0 4 false true := rfl
  have hhigh : parseStringHighSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 1 4 false = .error t .refused := by
    unfold parseStringHighSource
    dsimp only
    rw [hdecode]
    dsimp only
    rw [hbn]
    dsimp only
    rfl
  have hconstruct : parseStringPlainConstruct
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false true 4 1 3 (parserBodyBytes s0 1 4) =
      .error t .refused := by
    unfold parseStringPlainConstruct
    dsimp only
    rw [if_pos (show (true : Bool) = true from rfl)]
    rw [hhigh]
  have hpaf : parseStringPlainAfterFind
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false true 4 1 3 (parserBodyBytes s0 1 4) =
      .error t .refused := by
    unfold parseStringPlainAfterFind
    dsimp only
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
    exact hconstruct
  have hplain : parseStringPlainSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false true 4 1 3 (parserBodyBytes s0 1 4) =
      .error t .refused := by
    unfold parseStringPlainSource
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    exact hpaf
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .error t .refused := by
    unfold parseStringSource
    dsimp only
    simp [show s0.i = 0 from rfl, hscan, Bool.not_false, if_true,
      Nat.zero_add, show (4 : Nat) - (0 + 1) = 3 from rfl, hplain]
  have hoff : 1 ≤ s1.n := by
    simp [s1, s0, doc, witnessState, ByteString.size_literal]
  refine ⟨t, hsource, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact parserInv_set_refusal (S := sampleSingletons)
    (parserInv_set_sawHigh (S := sampleSingletons) hinv0) hoff
    (by intro h; cases h)

private theorem ws_plain_ascii_false_ok {doc : Bytes} {close : Nat}
    {body : List UInt8}
    (hscan : parserStringScanSource
        (sourceStringEffects sampleSingletons m1Alloc dictEnv)
        (witnessState doc 0 witnessRootSink) 0 =
      .done (witnessState doc 0 witnessRootSink) close false false)
    (hbody : parserBodyBytes (witnessState doc 0 witnessRootSink) 1 close =
      body)
    (hbound : ∀ b ∈ body, b.toNat ≤ 0x7F)
    (hclose : close + 1 ≤ doc.size) :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState doc 0 witnessRootSink) false = .ok t ∧
      t.i = close + 1 ∧ t.sawHigh = false ∧
      t.doc = (witnessState doc 0 witnessRootSink).doc ∧
      t.n = (witnessState doc 0 witnessRootSink).n ∧
      t.refusal = (witnessState doc 0 witnessRootSink).refusal ∧
      t.cacheOn = (witnessState doc 0 witnessRootSink).cacheOn ∧
      t.keyCache = (witnessState doc 0 witnessRootSink).keyCache ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.string (body.map (fun b => b.toNat))) := by
  let s0 := witnessState doc 0 witnessRootSink
  have hinv0 : ParserInv sampleSingletons s0 :=
    ws_witnessState_inv doc 0 (Nat.zero_le _)
  have hsimple0 : wsSimpleState s0 := ws_witnessState_simple doc 0
  have hs0doc : s0.doc = doc := rfl
  have hs0frames : s0.snk.base.frames = [] := by
    simp [s0, witnessState, witnessRootSink, witnessSink]
  obtain ⟨s', o, hOk⟩ := ws_newAscii_exists (s := s0) hinv0 hsimple0 hbound
  have hex : ∃ (s' : ParserState) (o : ObjId),
      ParserNewAsciiStringOk sampleSingletons dictEnv s0 s' body o :=
    ⟨s', o, hOk⟩
  obtain ⟨p1, p2, hchoose, hp⟩ := psw_chooseEffectCall_of_exists hex
  have hnew : (sourceStringEffects sampleSingletons m1Alloc dictEnv).newAscii
      s0 body = .ok (p1, p2) := by
    unfold sourceStringEffects
    dsimp only
    exact hchoose
  rcases ws_newAscii_rec hinv0 hp with ⟨st, hrec, hstcp⟩
  have hfr1 : p1.snk.base.frames = [] := by
    rw [hrec.hframes, hs0frames]
  have hpush : (sourceStringEffects sampleSingletons m1Alloc dictEnv).pushBuilt
      p1 (.ok p2) =
      ({ p1 with snk := p1.snk.setRoot (some p2) }, .ok ()) := by
    unfold sourceStringEffects
    dsimp only
    exact ws_pushRoot_call (A := m1Alloc) (E := dictEnv) (s := p1) (o := p2)
      hfr1
  let sPush : ParserState := { p1 with snk := p1.snk.setRoot (some p2) }
  let t : ParserState := { sPush with i := close + 1 }
  have hconstruct : parseStringPlainConstruct
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false false close 1 (close - 1) body = .ok t := by
    unfold parseStringPlainConstruct
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    rw [hnew]
    dsimp only
    rw [hpush]
  have hpaf : parseStringPlainAfterFind
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false false close 1 (close - 1) body = .ok t := by
    unfold parseStringPlainAfterFind
    dsimp only
    simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.not_false]
    exact hconstruct
  have hplain : parseStringPlainSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      s0 false false close 1 (close - 1) body = .ok t := by
    unfold parseStringPlainSource
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    exact hpaf
  have hsource : parseStringSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv) s0 false =
      .ok t := by
    unfold parseStringSource
    dsimp only
    rw [show s0.i = 0 from rfl, hscan]
    dsimp only
    simp [Bool.not_false, if_true, Nat.zero_add,
      show close - (0 + 1) = close - 1 from rfl, hbody]
    simpa [s0] using hplain
  have hprePush : p2 ∉ p1.snk.base.refs.inv.errRefs ∧
      p1.snk.trackedOccurs p2 + 1 ≤
        p1.snk.base.refs.inv.owned.occurs p2 ∧
      p2 ∉ p1.keyCache.ids :=
    ⟨hrec.herr, hrec.hslack, hrec.hkcFresh⟩
  have hpushFacts := ws_pushRoot_inv (S := sampleSingletons) (A := m1Alloc)
    (E := dictEnv) m1Alloc_admissible hrec.pinv hfr1 hprePush
  dsimp only at hpushFacts
  obtain ⟨hPinP, hdocP, hnP, hiP, hrefP, hsawP, hcoP, hkP, hmemP, hfrP,
    hinvP, hrootP, hslotP⟩ := hpushFacts
  have hsPushN : sPush.n = s0.n := hnP.trans hrec.hn
  have hPinT : ParserInv sampleSingletons t := by
    show ParserInv sampleSingletons { sPush with i := close + 1 }
    exact parserInv_set_i hPinP (by
      rw [hsPushN]
      simpa [s0, witnessState] using hclose)
  have htSaw : t.sawHigh = false := by
    change sPush.sawHigh = false
    rw [show sPush.sawHigh = p1.sawHigh from hsawP, hrec.hsaw]
    rfl
  have htdoc : t.doc = s0.doc := by
    change sPush.doc = s0.doc
    exact hdocP.trans hrec.hdoc
  have htn : t.n = s0.n := by
    change sPush.n = s0.n
    exact hnP.trans hrec.hn
  have htref : t.refusal = s0.refusal := by
    change sPush.refusal = s0.refusal
    exact hrefP.trans hrec.href
  have htco : t.cacheOn = s0.cacheOn := by
    change sPush.cacheOn = s0.cacheOn
    exact hcoP.trans hrec.hcacheOn
  have htk : t.keyCache = s0.keyCache := by
    change sPush.keyCache = s0.keyCache
    exact hkP.trans hrec.hkey
  refine ⟨t, some p2, hsource, rfl, htSaw, htdoc, htn, htref, htco, htk,
    hPinT, ?_, ?_⟩
  · show ParserRootSlot t.snk (some p2)
    exact hslotP
  · show ParserValueDenotes sampleSingletons t.mem t.snk (some p2)
        (.string (body.map (fun b => b.toNat)))
    refine ParserValueDenotes.string p2 st
      (body.map (fun b => b.toNat)) ?_ hstcp
    simpa [t, sPush, FusedDomState.setRoot] using hrec.cell

private theorem ws_long_ok :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState witnessLongStringDoc 0 witnessRootSink) false = .ok t ∧
      t.i = 36 ∧ t.sawHigh = false ∧
      t.doc = (witnessState witnessLongStringDoc 0 witnessRootSink).doc ∧
      t.n = (witnessState witnessLongStringDoc 0 witnessRootSink).n ∧
      t.refusal = (witnessState witnessLongStringDoc 0 witnessRootSink).refusal ∧
      t.cacheOn = (witnessState witnessLongStringDoc 0 witnessRootSink).cacheOn ∧
      t.keyCache = (witnessState witnessLongStringDoc 0 witnessRootSink).keyCache ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.string (List.replicate 34 0x61)) := by
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      (witnessState witnessLongStringDoc 0 witnessRootSink) 0 =
      .done (witnessState witnessLongStringDoc 0 witnessRootSink) 35 false
        false := rfl
  have hbody : parserBodyBytes
      (witnessState witnessLongStringDoc 0 witnessRootSink) 1 35 =
      List.replicate 34 (0x61 : UInt8) := by
    unfold parserBodyBytes
    rw [show (witnessState witnessLongStringDoc 0 witnessRootSink).doc =
        witnessLongStringDoc from rfl]
    unfold witnessLongStringDoc
    rw [ByteString.toList_eq_data_toList, ByteString.data_toList_take,
      ByteString.data_toList_drop, ByteString.data_toList_literal]
    rfl
  have hbound : ∀ b ∈ (List.replicate 34 (0x61 : UInt8)), b.toNat ≤ 0x7F := by
    intro b hb
    have hb' : b = 0x61 := by simpa using hb
    subst hb'
    decide
  have hres := ws_plain_ascii_false_ok (doc := witnessLongStringDoc)
    (close := 35) (body := List.replicate 34 (0x61 : UInt8))
    hscan hbody hbound (by decide)
  rcases hres with ⟨t, slot, hsource, hi, hsaw, hdoc, hn, href, hco, hkc,
    hinv, hroot, hval⟩
  refine ⟨t, slot, hsource, hi, hsaw, hdoc, hn, href, hco, hkc, hinv,
    hroot, ?_⟩
  simpa using hval

private theorem ws_short_ok :
    ∃ (t : ParserState) (slot : Option ObjId),
      parseStringSource (sourceStringEffects sampleSingletons m1Alloc dictEnv)
          (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
            witnessRootSink) false = .ok t ∧
      t.i = 4 ∧ t.sawHigh = false ∧
      t.doc = (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
        witnessRootSink).doc ∧
      t.n = (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
        witnessRootSink).n ∧
      t.refusal = (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
        witnessRootSink).refusal ∧
      t.cacheOn = (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
        witnessRootSink).cacheOn ∧
      t.keyCache = (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
        witnessRootSink).keyCache ∧
      ParserInv sampleSingletons t ∧
      ParserRootSlot t.snk slot ∧
      ParserValueDenotes sampleSingletons t.mem t.snk slot
        (.string [0x61, 0x62]) := by
  let doc := ByteString.literal [0x22, 0x61, 0x62, 0x22]
  have hscan : parserStringScanSource
      (sourceStringEffects sampleSingletons m1Alloc dictEnv)
      (witnessState doc 0 witnessRootSink) 0 =
      .done (witnessState doc 0 witnessRootSink) 3 false false := rfl
  have hbody : parserBodyBytes (witnessState doc 0 witnessRootSink) 1 3 =
      [0x61, 0x62] := by
    unfold parserBodyBytes
    rw [show (witnessState doc 0 witnessRootSink).doc = doc from rfl,
      ByteString.toList_eq_data_toList, ByteString.data_toList_take,
      ByteString.data_toList_drop, ByteString.data_toList_literal]
    rfl
  have hbound : ∀ b ∈ ([0x61, 0x62] : List UInt8), b.toNat ≤ 0x7F := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  have hres := ws_plain_ascii_false_ok (doc := doc) (close := 3)
    (body := ([0x61, 0x62] : List UInt8)) hscan hbody hbound (by decide)
  rcases hres with ⟨t, slot, hsource, hi, hsaw, hdoc, hn, href, hco, hkc,
    hinv, hroot, hval⟩
  refine ⟨t, slot, hsource, hi, hsaw, hdoc, hn, href, hco, hkc, hinv,
    hroot, ?_⟩
  simpa using hval

private theorem ws_scanner_witnesses :
    let eff := sourceStringEffects sampleSingletons m1Alloc dictEnv
    (parserStringScanSource eff
        (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
          witnessRootSink) 0 =
      .done (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
          witnessRootSink) 2 false false) ∧
    (parserStringScanSource eff
        (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
          witnessRootSink) 0 =
      .done (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
          witnessRootSink) 3 false true) ∧
    (parserStringScanSource eff
        (witnessState witnessLongStringDoc 0 witnessRootSink) 0 =
      .done (witnessState witnessLongStringDoc 0 witnessRootSink) 35 false false) ∧
    (parserStringScanSource eff
        (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
          witnessRootSink) 0 =
      .done (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
          witnessRootSink) 3 false false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem parseStringSource_witnesses :
    let eff := sourceStringEffects sampleSingletons m1Alloc dictEnv
    -- ASCII `"a"` with cache keys disabled: plain construct, framed key cache
    (let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
        witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parseStringSource eff s0 false = .ok t ∧
       t.i = 3 ∧ t.sawHigh = false ∧
       t.doc = s0.doc ∧ t.n = s0.n ∧
       t.refusal = s0.refusal ∧ t.cacheOn = s0.cacheOn ∧
       t.keyCache = s0.keyCache ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0x61])) ∧
    -- ASCII `"a"` with cache keys enabled: lookup miss then key store
    (let s0 := witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
        witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parseStringSource eff s0 true = .ok t ∧
       t.i = 3 ∧ t.sawHigh = false ∧
       t.doc = s0.doc ∧ t.n = s0.n ∧
       t.refusal = s0.refusal ∧ t.cacheOn = s0.cacheOn ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0x61]) ∧
       (∀ o, slot = some o →
         t.keyCache.single.getD 0x61 none = some o)) ∧
    -- deterministic scanner acceptance of the ASCII, high-byte, multi-block
    -- and short-tail bodies
    parserStringScanSource eff
        (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
          witnessRootSink) 0 =
      .done (witnessState (ByteString.literal [0x22, 0x61, 0x22]) 0
          witnessRootSink) 2 false false ∧
    parserStringScanSource eff
        (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
          witnessRootSink) 0 =
      .done (witnessState (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0
          witnessRootSink) 3 false true ∧
    parserStringScanSource eff
        (witnessState witnessLongStringDoc 0 witnessRootSink) 0 =
      .done (witnessState witnessLongStringDoc 0 witnessRootSink) 35 false false ∧
    parserStringScanSource eff
        (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
          witnessRootSink) 0 =
      .done (witnessState (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0
          witnessRootSink) 3 false false ∧
    -- escaped `"\u0041"` accepted with code point `0x41`
    (let sEsc := witnessState
        (ByteString.literal [0x22, 0x5C, 0x75, 0x30, 0x30, 0x34, 0x31, 0x22])
        0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parseStringSource eff sEsc true = .ok t ∧
       t.i = 8 ∧ t.sawHigh = false ∧
       t.doc = sEsc.doc ∧ t.n = sEsc.n ∧
       t.refusal = sEsc.refusal ∧ t.cacheOn = sEsc.cacheOn ∧
       t.keyCache = sEsc.keyCache ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0x41])) ∧
    -- surrogate pair `"\uD83D\uDE00"` accepted with `U+1F600`
    (let sSur := witnessState
        (ByteString.literal
          [0x22, 0x5C, 0x75, 0x44, 0x38, 0x33, 0x44, 0x5C, 0x75, 0x44,
           0x45, 0x30, 0x30, 0x22]) 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parseStringSource eff sSur false = .ok t ∧
       t.i = 14 ∧ t.sawHigh = false ∧
       t.doc = sSur.doc ∧ t.n = sSur.n ∧
       t.refusal = sSur.refusal ∧ t.cacheOn = sSur.cacheOn ∧
       t.keyCache = sSur.keyCache ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.string [0x1F600])) ∧
    -- raw high UTF-8 `"é"` accepted with `sawHigh = true` and code point `0xE9`
    (let sHigh := witnessState
        (ByteString.literal [0x22, 0xC3, 0xA9, 0x22]) 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parseStringSource eff sHigh false = .ok t ∧
       t.i = 4 ∧ t.sawHigh = true ∧
       t.doc = sHigh.doc ∧ t.n = sHigh.n ∧
       t.refusal = sHigh.refusal ∧ t.cacheOn = sHigh.cacheOn ∧
       t.keyCache = sHigh.keyCache ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot (.string [0xE9])) ∧
    -- multi-block `"aaaa…"` (34 body bytes) accepted
    (let sLong := witnessState witnessLongStringDoc 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parseStringSource eff sLong false = .ok t ∧
       t.i = 36 ∧ t.sawHigh = false ∧
       t.doc = sLong.doc ∧ t.n = sLong.n ∧
       t.refusal = sLong.refusal ∧ t.cacheOn = sLong.cacheOn ∧
       t.keyCache = sLong.keyCache ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.string (List.replicate 34 0x61))) ∧
    -- short-tail `"ab"` accepted
    (let sShort := witnessState
        (ByteString.literal [0x22, 0x61, 0x62, 0x22]) 0 witnessRootSink
     ∃ (t : ParserState) (slot : Option ObjId),
       parseStringSource eff sShort false = .ok t ∧
       t.i = 4 ∧ t.sawHigh = false ∧
       t.doc = sShort.doc ∧ t.n = sShort.n ∧
       t.refusal = sShort.refusal ∧ t.cacheOn = sShort.cacheOn ∧
       t.keyCache = sShort.keyCache ∧
       ParserInv sampleSingletons t ∧
       ParserRootSlot t.snk slot ∧
       ParserValueDenotes sampleSingletons t.mem t.snk slot
         (.string [0x61, 0x62])) ∧
    -- noncharacter raw body `U+FFFE` refusal
    (let sNc := witnessState
        (ByteString.literal [0x22, 0xEF, 0xBF, 0xBE, 0x22]) 0
        witnessRootSink
     ∃ t, parseStringSource eff sNc false = .error t .refused ∧
       t.i = 0 ∧ t.refusal.reason = sinkReasonNoncharacter ∧
       t.refusal.offset = 1 ∧ t.refusal.depth = false ∧
       t.sawHigh = true ∧ t.doc = sNc.doc ∧ t.n = sNc.n ∧
       ParserInv sampleSingletons t) ∧
    -- control character refusal
    (let sCtl := witnessState
        (ByteString.literal [0x22, 0x01, 0x22]) 0 witnessRootSink
     ∃ t, parseStringSource eff sCtl false = .error t .refused ∧
       t.i = 0 ∧ t.refusal.reason = sinkReasonControlCharacter ∧
       t.refusal.offset = 1 ∧ t.refusal.depth = false ∧
       t.sawHigh = false ∧ t.doc = sCtl.doc ∧ t.n = sCtl.n ∧
       ParserInv sampleSingletons t) ∧
    -- bad escape refusal
    (let sBadEsc := witnessState
        (ByteString.literal [0x22, 0x5C, 0x78, 0x22]) 0 witnessRootSink
     ∃ t, parseStringSource eff sBadEsc false = .error t .refused ∧
       t.i = 0 ∧ t.refusal.reason = sinkReasonBadEscape ∧
       t.refusal.offset = 1 ∧ t.refusal.depth = false ∧
       t.sawHigh = false ∧ t.doc = sBadEsc.doc ∧ t.n = sBadEsc.n ∧
       ParserInv sampleSingletons t) ∧
    -- malformed UTF-8 refusal
    (let sUtf8 := witnessState
        (ByteString.literal [0x22, 0xC3, 0x22]) 0 witnessRootSink
     ∃ t, parseStringSource eff sUtf8 false = .error t .refused ∧
       t.i = 0 ∧ t.refusal.reason = sinkReasonBadUtf8 ∧
       t.refusal.offset = 3 ∧ t.refusal.depth = false ∧
       t.sawHigh = true ∧ t.doc = sUtf8.doc ∧ t.n = sUtf8.n ∧
       ParserInv sampleSingletons t) ∧
    -- unterminated string refusal
    (let sEnd := witnessState
        (ByteString.literal [0x22, 0x61]) 0 witnessRootSink
     ∃ t, parseStringSource eff sEnd false = .error t .refused ∧
       t.i = 0 ∧ t.refusal.reason = sinkReasonUnexpectedEnd ∧
       t.refusal.offset = 0 ∧ t.refusal.depth = false ∧
       t.sawHigh = false ∧ t.doc = sEnd.doc ∧ t.n = sEnd.n ∧
       ParserInv sampleSingletons t) := by
  dsimp only
  exact ⟨ws_ascii_false, ws_ascii_true_ok, ws_scanner_witnesses.1,
    ws_scanner_witnesses.2.1, ws_scanner_witnesses.2.2.1,
    ws_scanner_witnesses.2.2.2, ws_esc0041_ok, ws_sur_ok, ws_raw_high_ok,
    ws_long_ok, ws_short_ok, ws_nonchar_refused, ws_ctl_refused,
    ws_badesc_refused, ws_utf8_refused, ws_end_refused⟩

private theorem cs_keyCachePrefixScanAux_bounds :
    ∀ (fuel : Nat) (stored requested : List UInt8) (i len : Nat),
      len - i = fuel → i ≤ stored.length → i ≤ requested.length →
      keyCachePrefixScanAux stored requested i len = true →
      len ≤ stored.length ∧ len ≤ requested.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro stored requested i len hn hstored hrequested h
      unfold keyCachePrefixScanAux at h
      by_cases hi : i < len
      · rw [if_pos hi] at h
        omega
      · rw [if_neg hi] at h
        omega
  | succ fuel ih =>
      intro stored requested i len hn hstored hrequested h
      unfold keyCachePrefixScanAux at h
      by_cases hi : i < len
      · rw [if_pos hi] at h
        cases hs : stored[i]? with
        | none => simp [hs] at h
        | some a =>
            cases hr : requested[i]? with
            | none => simp [hs, hr] at h
            | some b =>
                simp only [hs, hr] at h
                by_cases hab : a = b
                · simp only [hab, decide_true, Bool.true_and] at h
                  have hlt_s : i < stored.length :=
                    (List.getElem?_eq_some_iff.mp hs).1
                  have hlt_r : i < requested.length :=
                    (List.getElem?_eq_some_iff.mp hr).1
                  exact ih stored requested (i + 1) len (by omega)
                    (by omega) (by omega) h
                · simp only [hab, decide_false, Bool.false_and] at h
                  cases h
      · rw [if_neg hi] at h
        omega

private theorem cs_keyCachePrefixMatches_bounds {stored requested : List UInt8}
    {len : Nat} (h : keyCachePrefixMatches stored requested len = true) :
    len ≤ stored.length ∧ len ≤ requested.length := by
  unfold keyCachePrefixMatches keyCachePrefixScan at h
  exact cs_keyCachePrefixScanAux_bounds (len - 0) stored requested 0 len rfl
    (Nat.zero_le _) (Nat.zero_le _) (by simpa using h)

theorem keyCacheLookupTable_hit_metadata {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {key : ObjId} {kc' : GlobalKeyCache}
    (htable : kc.table.length = keyCacheSlots)
    (h : keyCacheLookupTable kc bytes len = (some key, kc')) :
    ∃ slot : KeyCacheSlot,
      slot = keyCacheTableCandidate kc bytes len ∧
      slot ∈ kc.table ∧ slot.obj = some key ∧ slot.len = len ∧
      keyCachePrefixMatches slot.bytes bytes len = true ∧
      slot.hash = keyCacheHash bytes len := by
  unfold keyCacheLookupTable at h
  cases hobj : (keyCacheTableCandidate kc bytes len).obj with
  | none =>
      simp only [hobj] at h
      simp at h
  | some obj =>
      simp only [hobj] at h
      by_cases hcond :
          (keyCacheTableCandidate kc bytes len).hash = keyCacheHash bytes len ∧
            (keyCacheTableCandidate kc bytes len).len = len ∧
            keyCachePrefixMatches (keyCacheTableCandidate kc bytes len).bytes
              bytes len = true
      · rw [if_pos hcond] at h
        injection h with hsome hkc'
        injection hsome with hkey
        have hmem : keyCacheTableCandidate kc bytes len ∈ kc.table := by
          unfold keyCacheTableCandidate keyCacheTableSlot
          apply list_getD_mem
          rw [htable]
          exact keyCacheSlotOfHash_lt _
        refine ⟨keyCacheTableCandidate kc bytes len, rfl, hmem, ?_,
          hcond.2.1, hcond.2.2, hcond.1⟩
        show (keyCacheTableCandidate kc bytes len).obj = some key
        rw [hobj]
        rw [← hkey]
      · rw [if_neg hcond] at h
        simp at h

theorem keyCacheLookup_hit_metadata {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {key : ObjId} {kc' : GlobalKeyCache}
    (htable : kc.table.length = keyCacheSlots)
    (h : keyCacheLookup kc bytes len = (some key, kc')) :
    (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
      bytes = b :: rest ∧ b.toNat < 128 ∧
      kc.single.getD b.toNat none = some key) ∨
    (∃ slot : KeyCacheSlot,
      slot = keyCacheTableCandidate kc bytes len ∧
      slot ∈ kc.table ∧ slot.obj = some key ∧ slot.len = len ∧
      keyCachePrefixMatches slot.bytes bytes len = true ∧
      slot.hash = keyCacheHash bytes len) := by
  unfold keyCacheLookup at h
  by_cases hgate : kc.enabled = false ∨ keyCacheMaxLen < len
  · rw [if_pos hgate] at h
    simp at h
  · rw [if_neg hgate] at h
    cases len with
    | zero =>
        right
        exact keyCacheLookupTable_hit_metadata htable (by simpa using h)
    | succ n =>
        cases n with
        | zero =>
            cases bytes with
            | nil =>
                right
                exact keyCacheLookupTable_hit_metadata htable
                  (by simpa using h)
            | cons b rest =>
                simp only [Nat.zero_add] at h
                by_cases hb : b.toNat < 128
                · rw [if_pos hb] at h
                  cases hslot : kc.single.getD b.toNat none with
                  | none =>
                      rw [hslot] at h
                      simp at h
                  | some obj =>
                      rw [hslot] at h
                      injection h with hsome hkc'
                      injection hsome with hkey
                      left
                      refine ⟨rfl, b, rest, rfl, hb, ?_⟩
                      rw [hslot]
                      rw [← hkey]
                · rw [if_neg hb] at h
                  right
                  exact keyCacheLookupTable_hit_metadata htable
                    (by simpa using h)
        | succ m =>
            right
            exact keyCacheLookupTable_hit_metadata htable
              (by simpa using h)

private theorem cs_parserKeyBytesCodePoints_single {b : UInt8}
    (hb : b.toNat < 128) :
    parserKeyBytesCodePoints? [b] = some [b.toNat] := by
  have hb80 : b < 0x80 := by
    rw [UInt8.lt_iff_toNat_lt]
    simpa using hb
  have hidx : (ByteString.literal [b])[0]? = some b := by
    rw [ByteString.getElem?_literal]
    rfl
  have h0 : (ByteString.literal [b])[0] = b :=
    (ByteString.getElem?_eq_some_iff.mp hidx).2
  have hstep : ModelFused.utf8Step (ByteString.literal [b]) 0 1 =
      some (b.toNat, 1) := by
    unfold ModelFused.utf8Step
    rw [dif_pos (show (0 : Nat) < 1 by omega)]
    simp [hidx, hb80]
    constructor
    · rw [h0]
      exact hb80
    · rw [h0]
  unfold parserKeyBytesCodePoints? ModelFused.decodeBody
  change ModelFused.decodeBodyFrom (ByteString.literal [b]) 1 1 0 =
    some [b.toNat]
  unfold ModelFused.decodeBodyFrom
  simp [hstep, ModelFused.decodeBodyFrom]

theorem sourceStringEffects_cacheLookup_hit_agreement
    {S : Singletons} {A : AllocOp} {E : Env} {s : ParserState}
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s) :
    ParserCacheStringHitAgreement S (sourceStringEffects S A E) s := by
  rcases hcontent with ⟨hsingle, htable, hlocal⟩
  refine ⟨?_, ?_⟩
  · intro bytes len key st st' hheap hkc h
    unfold sourceStringEffects at h
    dsimp only at h
    unfold keyCacheLookupInv at h
    dsimp only at h
    rw [hkc] at h
    cases hout : keyCacheLookup s.keyCache bytes len with
    | mk opt kc' =>
        rw [hout] at h
        dsimp only at h
        cases opt with
        | none =>
            injection h with hopt _
            cases hopt
        | some o =>
            injection h with hopt hs'
            injection hopt with hkey
            have hhit : keyCacheLookup s.keyCache bytes len =
                (some key, kc') := by
              rw [hout, hkey]
            have hmeta := keyCacheLookup_hit_metadata
              (kc := s.keyCache) (bytes := bytes) (len := len) (key := key)
              (kc' := kc') hinv.keyCacheValid.table_len hhit
            cases hmeta with
            | inl hmetaSingle =>
                rcases hmetaSingle with ⟨rfl, b, rest, rfl, hb, hslot⟩
                obtain ⟨c, ps, hlook, hobj, hcps, hbn⟩ :=
                  hsingle b.toNat key hslot
                refine ⟨c, ps, hlook, hobj, ?_, ?_⟩
                · have hdec := cs_parserKeyBytesCodePoints_single hb
                  simpa [List.take, hcps] using hdec
                · simpa [List.take, UInt8.ofNat_toNat] using hbn
            | inr hmetaTable =>
                rcases hmetaTable with
                  ⟨slot, hslotEq, hmem, hobj, hlenSlot, hprefix, hhash⟩
                obtain ⟨c, ps, hlook, hobjc, hcps, hbn⟩ :=
                  htable slot hmem key hobj
                have hbounds := cs_keyCachePrefixMatches_bounds hprefix
                have htake : slot.bytes.take slot.len = bytes.take len := by
                  rw [hlenSlot]
                  exact (keyCachePrefixMatches_eq_true_iff slot.bytes bytes len
                    hbounds.1 hbounds.2).mp hprefix
                have htake' : slot.bytes.take len = bytes.take len := by
                  rw [hlenSlot] at htake
                  exact htake
                refine ⟨c, ps, hlook, hobjc, ?_, ?_⟩
                · rw [htake] at hcps
                  exact hcps
                · simpa [htake', hlenSlot] using hbn
  · intro bytes len key hfind
    have hcon := Fused_findKey_contract (S := S) (m := s.mem)
      (st := s.snk.base) hinv.dom.valid bytes len
    dsimp only at hcon
    obtain ⟨_, _, _, _, _, _, _, _, hgate, hnone, hdis, hhit, _⟩ := hcon
    by_cases hg : ¬ s.snk.base.cacheEnabled ∨ keyCacheMaxKey < len
    · have hout := hgate hg
      rw [hout] at hfind
      simp at hfind
    · cases hk : s.snk.base.keyCache with
      | none =>
          have hout := hnone hk
          rw [hout] at hfind
          simp at hfind
      | some kc =>
          by_cases hd : kc.disabled = true
          · have hout := hdis kc hk hd
            rw [hout] at hfind
            simp at hfind
          · have hdisF : kc.disabled = false := by
              cases hcase : kc.disabled with
              | false => rfl
              | true => exact absurd hcase hd
            have hen : s.snk.base.cacheEnabled = true := by
              cases hcase : s.snk.base.cacheEnabled with
              | false => exact absurd (Or.inl (by simp [hcase])) hg
              | true => rfl
            have hlenMax : len ≤ keyCacheMaxKey := by
              by_cases hlt : keyCacheMaxKey < len
              · exact absurd (Or.inr hlt) hg
              · omega
            have hhf := hhit kc hk hen hlenMax hdisF
            rcases hhf with ⟨hout1, hout2, hhitmeta, hmiss⟩
            have hfind' : (keyCacheLookupAux bytes len kc
                (keyHashSlot bytes len) Zjson.MemoryBridge.keyCacheSlots).1 =
                some key := by
              rw [← hout1]
              exact hfind
            rcases hhitmeta key hfind' with ⟨e, hmemSlots, hmatch, hobj⟩
            have hmemFilter : e ∈ kc.slots.filterMap id :=
              List.mem_filterMap.mpr ⟨some e, hmemSlots, rfl⟩
            have hmt : e.len = len ∧ e.bytes.take len = bytes.take len := by
              unfold KeyEntry.matchesB at hmatch
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
              exact hmatch
            have hlocKc : ∀ e : KeyEntry, e ∈ kc.slots.filterMap id →
                ∃ (c : HeapObject) (ps : PyStr),
                  s.snk.base.refs.inv.heap.lookup e.obj = some c ∧
                  c.obj = .str ps ∧
                  parserKeyBytesCodePoints? (e.bytes.take e.len) = some ps.codePoints ∧
                  ModelFused.bodyNonchar (ByteString.literal (e.bytes.take e.len))
                    0 e.len = none := by
              simpa [hk] using hlocal
            rcases hlocKc e hmemFilter with ⟨c, ps, hlook, hobjc, hcps, hbn⟩
            have hbn' : ModelFused.bodyNonchar
                (ByteString.literal (bytes.take len)) 0 len = none := by
              simpa only [hmt.1, hmt.2] using hbn
            exact ⟨e, ⟨kc, rfl, hmemFilter⟩, hobj, hmt.1, hmt.2, hbn'⟩

theorem ParserKeyCacheContent.preserve_of_frames {s t : ParserState}
    (hc : ParserKeyCacheContent s) (hh : HeapObjPres s t)
    (hgc : t.keyCache = s.keyCache)
    (hlc : t.snk.base.keyCache = s.snk.base.keyCache) :
    ParserKeyCacheContent t := by
  rcases hc with ⟨hsingle, htable, hlocal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i o hget
    rw [hgc] at hget
    rcases hsingle i o hget with ⟨c, ps, hlook, hobj, hpts, hbn⟩
    rcases hh o c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hbn⟩
  · intro slot hslot o hobj
    rw [hgc] at hslot
    rcases htable slot hslot o hobj with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
    rcases hh o c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hbn⟩
  · cases hk : s.snk.base.keyCache with
    | none =>
        rw [hlc, hk]
        trivial
    | some kc =>
        rw [hlc, hk]
        simp only [hk] at hlocal
        intro e he
        rcases hlocal e he with ⟨c, ps, hlook, hobj, hpts, hbn⟩
        rcases hh e.obj c hlook with ⟨c', hlook', hobj'⟩
        exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hbn⟩

theorem ParserKeyCacheContent.preserve_of_cache_frames {s t : ParserState}
    (hc : ParserKeyCacheContent s) (hh : HeapObjPres s t)
    (hsingle : t.keyCache.single = s.keyCache.single)
    (htable : t.keyCache.table = s.keyCache.table)
    (hlc : t.snk.base.keyCache = s.snk.base.keyCache) :
    ParserKeyCacheContent t := by
  rcases hc with ⟨hsingleOld, htableOld, hlocal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i o hget
    rw [hsingle] at hget
    rcases hsingleOld i o hget with ⟨c, ps, hlook, hobj, hpts, hbn⟩
    rcases hh o c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hbn⟩
  · intro slot hslot o hobj
    rw [htable] at hslot
    rcases htableOld slot hslot o hobj with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
    rcases hh o c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hbn⟩
  · cases hk : s.snk.base.keyCache with
    | none =>
        rw [hlc, hk]
        trivial
    | some kc =>
        rw [hlc, hk]
        simp only [hk] at hlocal
        intro e he
        rcases hlocal e he with ⟨c, ps, hlook, hobj, hpts, hbn⟩
        rcases hh e.obj c hlook with ⟨c', hlook', hobj'⟩
        exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hbn⟩

private theorem pskc_source_cacheLookup_content {S : Singletons} {A : AllocOp}
    {E : Env} {s : ParserState} (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s) (bytes : List UInt8) (len : Nat)
    (hlen : len ≤ bytes.length) :
    ParserInv S ((sourceStringEffects S A E).cacheLookup s bytes len).2 ∧
    ParserKeyCacheContent
      ((sourceStringEffects S A E).cacheLookup s bytes len).2 ∧
    ((sourceStringEffects S A E).cacheLookup s bytes len).2.keyCache.single =
      s.keyCache.single ∧
    ((sourceStringEffects S A E).cacheLookup s bytes len).2.keyCache.table =
      s.keyCache.table ∧
    ((sourceStringEffects S A E).cacheLookup s bytes len).2.snk = s.snk := by
  have h := keyCacheLookupInv_contract (S := S) hinv bytes len hlen
  dsimp only at h
  rcases h with ⟨hinv2, hsingle, htable, _, _, _, _⟩
  unfold sourceStringEffects
  dsimp only
  refine ⟨hinv2, ?_, hsingle, htable, ?_⟩
  · exact ParserKeyCacheContent.preserve_of_cache_frames hcontent
      (HeapObjPres.of_inv_eq (by unfold keyCacheLookupInv; rfl))
      hsingle htable (by unfold keyCacheLookupInv; rfl)
  · unfold keyCacheLookupInv
    rfl

def ParserKeyCacheFrame (s t : ParserState) : Prop :=
  t.keyCache = s.keyCache ∧ t.snk.base.keyCache = s.snk.base.keyCache

theorem ParserKeyCacheContent.of_keyCacheFrame {s t : ParserState}
    (hc : ParserKeyCacheContent s) (hheap : HeapObjPres s t)
    (hframe : ParserKeyCacheFrame s t) :
    ParserKeyCacheContent t :=
  ParserKeyCacheContent.preserve_of_frames hc hheap hframe.1 hframe.2

/-! ## Key-cache frame and content preservation -/

private def KeyHeapFrame (s t : ParserState) : Prop :=
  ParserKeyCacheFrame s t ∧ HeapObjPres s t

private theorem KeyHeapFrame.refl (s : ParserState) : KeyHeapFrame s s :=
  ⟨⟨rfl, rfl⟩, HeapObjPres.refl s⟩

private theorem KeyHeapFrame.trans {s t u : ParserState}
    (hst : KeyHeapFrame s t) (htu : KeyHeapFrame t u) :
    KeyHeapFrame s u :=
  ⟨⟨htu.1.1.trans hst.1.1, htu.1.2.trans hst.1.2⟩,
    HeapObjPres.trans hst.2 htu.2⟩

private theorem KeyHeapFrame.of_same_parts {s t : ParserState}
    (hkc : t.keyCache = s.keyCache)
    (hlk : t.snk.base.keyCache = s.snk.base.keyCache)
    (hheap : t.snk.base.refs.inv = s.snk.base.refs.inv) :
    KeyHeapFrame s t :=
  ⟨⟨hkc, hlk⟩, HeapObjPres.of_inv_eq hheap⟩

private def ScanKeyHeapOutcome (s : ParserState) :
    ScanOutcome ParserState → Prop
  | .ok t => KeyHeapFrame s t
  | .error t _ => KeyHeapFrame s t
  | .outOfFuel _ => True

private theorem ScanKeyHeapOutcome.congr_base {s s' : ParserState}
    (hss' : KeyHeapFrame s s') {r : ScanOutcome ParserState}
    (h : ScanKeyHeapOutcome s' r) :
    ScanKeyHeapOutcome s r := by
  cases r with
  | ok t =>
      simp only [ScanKeyHeapOutcome] at h ⊢
      exact KeyHeapFrame.trans hss' h
  | error t e =>
      simp only [ScanKeyHeapOutcome] at h ⊢
      exact KeyHeapFrame.trans hss' h
  | outOfFuel t =>
      simp only [ScanKeyHeapOutcome] at h ⊢

private theorem parserFailSource_keyHeap (s : ParserState) (reason offset : Nat) :
    KeyHeapFrame s (parserFailSource s reason offset).1 := by
  unfold parserFailSource
  dsimp only
  exact KeyHeapFrame.of_same_parts rfl rfl rfl

private theorem parserFailOutcome_scanKeyHeap (s : ParserState)
    (reason offset : Nat) :
    ScanKeyHeapOutcome s (parserFailOutcome s reason offset) := by
  unfold ScanKeyHeapOutcome parserFailOutcome
  exact parserFailSource_keyHeap s reason offset

private theorem newAscii_ok_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newAscii s bytes = .ok (s', o)) :
    KeyHeapFrame s s' := by
  have hok := heff.newAscii_ok hinv h
  unfold ParserNewAsciiStringOk at hok
  rcases hok with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound,
    hcell, hms, himg, hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  exact ⟨⟨hkc, ParserStringReceiverFrame.keyCache_eq hrecv⟩,
    unicodeNewSuccess_heapPres hsucc⟩

private theorem newUnicodeKnown_ok_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeKnown s bytes nchars maxchar = .ok (s', o)) :
    KeyHeapFrame s s' := by
  have hok := heff.newUnicodeKnown_ok hinv h
  unfold ParserNewUnicodeKnownOk at hok
  rcases hok with ⟨r, out, st, cs, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, himg, h14, h15, h16, h17, h18, h19, h20, hrecv⟩
  exact ⟨⟨h18, ParserStringReceiverFrame.keyCache_eq hrecv⟩,
    unicodeNewSuccess_heapPres h1⟩

private theorem newUnicodeFromCodes_ok_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {codes : List Nat} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeFromCodes s codes nchars maxchar =
      .ok (s', o)) :
    KeyHeapFrame s s' := by
  have hok := heff.newUnicodeFromCodes_ok hinv h
  unfold ParserNewUnicodeFromCodesOk at hok
  rcases hok with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, himg, h17, h18, h19,
    h20, h21, h22, h23, hrecv⟩
  exact ⟨⟨h21, ParserStringReceiverFrame.keyCache_eq hrecv⟩,
    unicodeNewSuccess_heapPres h1⟩

private theorem pushBuilt_keyFrame {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit}
    (hinv : ParserInv S s)
    (hpre : ∀ o : ObjId, built = .ok o →
      o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids)
    (h : effects.pushBuilt s built = (s', r)) :
    ParserKeyCacheFrame s s' := by
  have hs := heff.pushBuilt_spec hinv hpre h
  obtain ⟨_, _, _, _, _, _, _, hg, hl, _⟩ := hs
  exact ⟨hg, hl⟩

private theorem pushBuilt_errorBuilt_heap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {f : Fail} {r : Except Fail Unit}
    (hinv : ParserInv S s)
    (h : effects.pushBuilt s (.error f) = (s', r)) :
    HeapObjPres s s' := by
  cases r with
  | ok u =>
      cases u
      have hsh := pushBuilt_errorBuilt_shape (S := S)
        (effects := effects) heff (s := s) (s' := s') (f := f)
        (r := .ok ()) hinv h
      rcases hsh with ⟨_, _, _, _, _, hheap, _⟩
      exact hheap
  | error err =>
      have hsh := pushBuilt_errorBuilt_shape (S := S)
        (effects := effects) heff (s := s) (s' := s') (f := f)
        (r := .error err) hinv h
      rcases hsh with ⟨_, _, _, _, _, hheap, _⟩
      exact hheap

private theorem pushBuilt_errorBuilt_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {f : Fail} {r : Except Fail Unit}
    (hinv : ParserInv S s)
    (h : effects.pushBuilt s (.error f) = (s', r)) :
    KeyHeapFrame s s' := by
  have hpre : ∀ o : ObjId, (Except.error f : Except Fail ObjId) = .ok o →
      o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids := by
    intro o ho
    cases ho
  exact ⟨pushBuilt_keyFrame (S := S) (effects := effects) heff hinv hpre h,
    pushBuilt_errorBuilt_heap (S := S) (effects := effects) heff hinv h⟩

private theorem constructor_pushBuilt_ok_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s1 s2 : ParserState} {obj : ObjId} {r : Except Fail Unit}
    (hsr1 : SameStackRootFrames s s1)
    (hkh1 : KeyHeapFrame s s1)
    (hinv1 : ParserInv S s1)
    (hpre1 : obj ∉ s1.snk.base.refs.inv.errRefs ∧
      s1.snk.trackedOccurs obj + 1 ≤
        s1.snk.base.refs.inv.owned.occurs obj ∧
      obj ∉ s1.keyCache.ids)
    (hfresh1 : obj ∉ s.snk.base.refs.inv.heap.objects)
    (hpb : effects.pushBuilt s1 (.ok obj) = (s2, r)) :
    KeyHeapFrame s s2 := by
  have hpre' : ∀ o', (Except.ok obj : Except Fail ObjId) = .ok o' →
      o' ∉ s1.snk.base.refs.inv.errRefs ∧
      s1.snk.trackedOccurs o' + 1 ≤
        s1.snk.base.refs.inv.owned.occurs o' ∧
      o' ∉ s1.keyCache.ids := by
    intro o' ho'
    injection ho' with hEq
    subst hEq
    exact hpre1
  have hkf2 := pushBuilt_keyFrame (S := S) (effects := effects) heff
    (s := s1) (s' := s2) (built := .ok obj) (r := r) hinv1 hpre' hpb
  have hh : ∀ (x : ObjId) (c : HeapObject), x ≠ obj →
      s1.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        s2.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
    cases r with
    | ok u =>
        cases u
        have hsh := pushBuilt_ok_shape (S := S)
          (effects := effects) heff (s := s1) (s' := s2) (o := obj)
          (r := .ok ()) hinv1 hpre1 hpb
        rcases hsh with ⟨_, _, _, _, _, _, hheap, _⟩
        exact hheap
    | error err =>
        have hsh := pushBuilt_ok_shape (S := S)
          (effects := effects) heff (s := s1) (s' := s2) (o := obj)
          (r := .error err) hinv1 hpre1 hpb
        rcases hsh with ⟨_, _, _, _, _, hheap, _⟩
        exact hheap
  exact ⟨⟨hkf2.1.trans hkh1.1.1, hkf2.2.trans hkh1.1.2⟩,
    HeapObjPres.compose_fresh hsr1.2.2.2.2.2 hfresh1 hh⟩

private def FastEscapedKeyHeap (s : ParserState) :
    FastEscapedResult → Prop
  | .accepted t => KeyHeapFrame s t
  | .declined t => KeyHeapFrame s t
  | .failed t _ => KeyHeapFrame s t

private theorem fastEscapedAux_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (codes : List Nat) (rawHigh : Bool),
      ParserInv S s ->
      FastEscapedKeyHeap s
        (fastEscapedAux effects q fuel s i o maxchar codes rawHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar codes rawHigh hinv
      simp only [fastEscapedAux, FastEscapedKeyHeap]
      exact KeyHeapFrame.refl s
  | succ fuel ih =>
      intro s i o maxchar codes rawHigh hinv
      simp only [fastEscapedAux]
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge, FastEscapedKeyHeap]
        exact KeyHeapFrame.refl s
      · simp only [if_neg hge]
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc]
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc]
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb, FastEscapedKeyHeap]
                      exact pushBuilt_errorBuilt_keyHeap (S := S)
                        (effects := effects) heff (s := s) (s' := s2)
                        (f := f) (r := .error f2) hinv hpb
                  | ok u =>
                      cases u
                      simp only [hpb, FastEscapedKeyHeap]
                      exact pushBuilt_errorBuilt_keyHeap (S := S)
                        (effects := effects) heff (s := s) (s' := s2)
                        (f := f) (r := .ok ()) hinv hpb
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc]
              obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
                newUnicodeFromCodes_ok_facts (effects := effects) heff
                  (s := s) (s' := s1) hinv hnc
              have hkh1 := newUnicodeFromCodes_ok_keyHeap (effects := effects)
                heff (s := s) (s' := s1) hinv hnc
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      simp only [hpb, FastEscapedKeyHeap]
                      exact constructor_pushBuilt_ok_keyHeap (S := S)
                        (effects := effects) heff (s := s) (s1 := s1)
                        (s2 := s2) (obj := obj) (r := .error f)
                        hsr1 hkh1 hinv1 hpre1 hfresh1 hpb
                  | ok u =>
                      cases u
                      simp only [hpb, FastEscapedKeyHeap]
                      exact constructor_pushBuilt_ok_keyHeap (S := S)
                        (effects := effects) heff (s := s) (s1 := s1)
                        (s2 := s2) (obj := obj) (r := .ok ())
                        hsr1 hkh1 hinv1 hpre1 hfresh1 hpb
        · simp only [if_neg hc]
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl, FastEscapedKeyHeap]
            exact KeyHeapFrame.refl s
          · simp only [if_neg hctrl]
            by_cases hne : parserDocByte s i ≠ 0x5C
            · simp only [if_pos hne]
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii]
                by_cases ho : o ≥ 64
                · simp only [if_pos ho, FastEscapedKeyHeap]
                  exact KeyHeapFrame.refl s
                · simp only [if_neg ho]
                  exact ih s (i + 1) (o + 1) maxchar
                    (codes ++ [(parserDocByte s i).toNat]) rawHigh hinv
              · simp only [if_neg hascii]
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu, FastEscapedKeyHeap]
                    exact KeyHeapFrame.refl s
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc, FastEscapedKeyHeap]
                      exact KeyHeapFrame.refl s
                    · simp only [if_neg hnc]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho, FastEscapedKeyHeap]
                        exact KeyHeapFrame.refl s
                      · simp only [if_neg ho]
                        exact ih s (i + k) (o + 1) (Nat.max maxchar cp)
                          (codes ++ [cp]) true hinv
            · simp only [if_neg hne]
              try dsimp only
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1, FastEscapedKeyHeap]
                exact KeyHeapFrame.refl s
              · simp only [if_neg hi1]
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue]
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4, FastEscapedKeyHeap]
                    exact KeyHeapFrame.refl s
                  · simp only [if_neg h4]
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx, FastEscapedKeyHeap]
                        exact KeyHeapFrame.refl s
                    | some hi =>
                        simp only [hhx]
                        try dsimp only
                        change FastEscapedKeyHeap s
                          (match
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                           | none => .declined s
                           | some (cp, next) =>
                               if IsNoncharacter cp then .declined s
                               else if o ≥ 64 then .declined s
                               else
                                 fastEscapedAux effects q fuel s next (o + 1)
                                   (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                   (codes ++ [cp]) rawHigh)
                        cases hres_val :
                            (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                              if 0xDC00 ≤ hi then none
                              else if (i + 1 + 5) + 1 ≥ s.n then none
                              else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                  parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                              else if (i + 1 + 5) + 5 ≥ s.n then none
                              else
                                match parserHex4At s ((i + 1 + 5) + 2) with
                                | none => none
                                | some lo =>
                                    if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                    else
                                      some (0x10000 +
                                        ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                        (i + 1 + 5) + 6)
                            else some (hi, i + 1 + 5)) with
                        | none =>
                            simp only [hres_val, FastEscapedKeyHeap]
                            exact KeyHeapFrame.refl s
                        | some p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hres_val]
                            by_cases hnc : IsNoncharacter cp = true
                            · simp only [if_pos hnc, FastEscapedKeyHeap]
                              exact KeyHeapFrame.refl s
                            · simp only [if_neg hnc]
                              by_cases ho : o ≥ 64
                              · simp only [if_pos ho, FastEscapedKeyHeap]
                                exact KeyHeapFrame.refl s
                              · simp only [if_neg ho]
                                exact ih s next (o + 1)
                                  (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                  (codes ++ [cp]) rawHigh hinv
                · simp only [if_neg hue]
                  try dsimp only
                  generalize hcp_def :
                      (if parserDocByte s (i + 1) = 0x22 then some 0x22
                       else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                       else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                       else if parserDocByte s (i + 1) = 0x62 then some 0x08
                       else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                       else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                       else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                       else if parserDocByte s (i + 1) = 0x74 then some 0x09
                       else none) = cpOpt
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val, FastEscapedKeyHeap]
                      exact KeyHeapFrame.refl s
                  | some cp =>
                      simp only [hcp_val]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho, FastEscapedKeyHeap]
                        exact KeyHeapFrame.refl s
                      · simp only [if_neg ho]
                        exact ih s (i + 1 + 1) (o + 1)
                          (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                          (codes ++ [cp]) rawHigh hinv

private theorem fastEscapedSource_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) :
    FastEscapedKeyHeap s (fastEscapedSource effects s q) := by
  unfold fastEscapedSource
  exact fastEscapedAux_keyHeap (effects := effects) heff q (s.n + 1) s
    (q + 1) 0 0 [] false hinv

private def ParserStringScanKeyHeap (s : ParserState) :
    ParserStringScan → Prop
  | .done t _ _ _ => KeyHeapFrame s t
  | .accepted t => KeyHeapFrame s t
  | .error t _ => KeyHeapFrame s t

private theorem parserTailScan_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      ParserInv S s ->
      ParserStringScanKeyHeap s
        (parserTailScan effects q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hinv
      simp only [parserTailScan, ParserStringScanKeyHeap]
      exact parserFailSource_keyHeap s sinkReasonUnexpectedEnd q
  | succ fuel ih =>
      intro s j special high hinv
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge, ParserStringScanKeyHeap]
        exact parserFailSource_keyHeap s sinkReasonUnexpectedEnd q
      · simp only [if_neg hge]
        by_cases hq : parserDocByte s j = 0x22
        · simp only [if_pos hq, ParserStringScanKeyHeap]
          exact KeyHeapFrame.refl s
        · simp only [if_neg hq]
          by_cases hb : parserDocByte s j = 0x5C
          · simp only [if_pos hb]
            have hfs := fastEscapedSource_keyHeap (effects := effects) heff
              s q hinv
            cases hf : fastEscapedSource effects s q with
            | accepted s' =>
                simp only [hf] at hfs ⊢
                simpa [FastEscapedKeyHeap, ParserStringScanKeyHeap] using hfs
            | failed s' e =>
                simp only [hf] at hfs ⊢
                simpa [FastEscapedKeyHeap, ParserStringScanKeyHeap] using hfs
            | declined _ =>
                simp only [hf]
                exact ih s (j + 2) true high hinv
          · simp only [if_neg hb]
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20))
              (high || decide (0x80 ≤ (parserDocByte s j).toNat))
              hinv

private theorem parserBlockScan_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      ParserInv S s ->
      ParserStringScanKeyHeap s
        (parserBlockScan effects q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hinv
      simp only [parserBlockScan]
      exact parserTailScan_keyHeap (effects := effects) heff q (s.n + 1)
        s i special hvHigh hinv
  | succ fuel ih =>
      intro s i special hvHigh hinv
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            simp only [hfs]
            exact ih s (i + 32) special hvHigh' hinv
        | some k =>
            simp only [hfs]
            by_cases hq : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hq, ParserStringScanKeyHeap]
              exact KeyHeapFrame.refl s
            · simp only [if_neg hq]
              by_cases hb : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hb]
                have hfs' := fastEscapedSource_keyHeap (effects := effects)
                  heff s q hinv
                cases hf : fastEscapedSource effects s q with
                | accepted s' =>
                    simp only [hf] at hfs' ⊢
                    simpa [FastEscapedKeyHeap, ParserStringScanKeyHeap] using hfs'
                | failed s' e =>
                    simp only [hf] at hfs' ⊢
                    simpa [FastEscapedKeyHeap, ParserStringScanKeyHeap] using hfs'
                | declined _ =>
                    simp only [hf]
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close =>
                        simp only [hclose, ParserStringScanKeyHeap]
                        exact KeyHeapFrame.refl s
                    | none =>
                        simp only [hclose, ParserStringScanKeyHeap]
                        exact parserFailSource_keyHeap s sinkReasonUnexpectedEnd q
              · simp only [if_neg hb]
                cases hclose : ModelFused.findClose s.doc q with
                | some close =>
                    simp only [hclose, ParserStringScanKeyHeap]
                    exact KeyHeapFrame.refl s
                | none =>
                    simp only [hclose, ParserStringScanKeyHeap]
                    exact parserFailSource_keyHeap s sinkReasonUnexpectedEnd q
      · simp only [if_neg hfit]
        exact parserTailScan_keyHeap (effects := effects) heff q (s.n + 1)
          s i special hvHigh hinv

private theorem parserStringScanSource_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) :
    ParserStringScanKeyHeap s (parserStringScanSource effects s q) := by
  unfold parserStringScanSource
  exact parserBlockScan_keyHeap (effects := effects) heff q (s.n + 1) s
    (q + 1) false false hinv

private theorem parseStringHighSource_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (bodyStart close : Nat) (cacheKeys : Bool)
    (hinv : ParserInv S s) (hcacheKeys : cacheKeys = false) :
    ScanKeyHeapOutcome s
      (parseStringHighSource effects s bodyStart close cacheKeys) := by
  unfold parseStringHighSource
  dsimp only
  let s1 : ParserState := { s with sawHigh := true }
  have hinv1 : ParserInv S s1 := parserInv_set_sawHigh hinv
  have hss1 : KeyHeapFrame s s1 := KeyHeapFrame.of_same_parts rfl rfl rfl
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      exact ScanKeyHeapOutcome.congr_base hss1
        (parserFailOutcome_scanKeyHeap s1 sinkReasonBadUtf8 s.n)
  | some cs =>
      dsimp only
      cases hnon : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          exact ScanKeyHeapOutcome.congr_base hss1
            (parserFailOutcome_scanKeyHeap s1 sinkReasonNoncharacter k)
      | none =>
          dsimp only
          let body := parserBodyBytes s1 bodyStart close
          let len := close - bodyStart
          cases hnew : effects.newUnicodeKnown s1 body cs.length
              (parserMaxCodePoint cs) with
          | error f =>
              dsimp only
              cases hpb : effects.pushBuilt s1 (.error f) with
              | mk s2 r2 =>
                  cases r2 with
                  | error f2 =>
                      dsimp only
                      have hkh2 := pushBuilt_errorBuilt_keyHeap (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (f := f) (r := .error f2) hinv1 hpb
                      simp only [ScanKeyHeapOutcome]
                      exact KeyHeapFrame.trans hss1 hkh2
                  | ok u =>
                      cases u
                      dsimp only
                      have hkh2 := pushBuilt_errorBuilt_keyHeap (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (f := f) (r := .ok ()) hinv1 hpb
                      simp only [ScanKeyHeapOutcome]
                      exact KeyHeapFrame.trans hss1 hkh2
          | ok pair =>
              obtain ⟨s2, obj⟩ := pair
              dsimp only
              obtain ⟨hinv2, hsr2, hpre2, hfresh2⟩ :=
                newUnicodeKnown_ok_facts (effects := effects) heff (s := s1)
                  (s' := s2) hinv1 hnew
              have hkh2 := newUnicodeKnown_ok_keyHeap (effects := effects)
                heff (s := s1) (s' := s2) hinv1 hnew
              cases hpb : effects.pushBuilt s2 (.ok obj) with
              | mk s3 r3 =>
                  cases r3 with
                  | error f2 =>
                      dsimp only
                      have hkh3 := constructor_pushBuilt_ok_keyHeap (S := S)
                        (effects := effects) heff (s := s1) (s1 := s2)
                        (s2 := s3) (obj := obj) (r := .error f2)
                        hsr2 hkh2 hinv2 hpre2 hfresh2 hpb
                      simp only [ScanKeyHeapOutcome]
                      exact KeyHeapFrame.trans hss1 hkh3
                  | ok u =>
                      cases u
                      dsimp only
                      have hkh3 := constructor_pushBuilt_ok_keyHeap (S := S)
                        (effects := effects) heff (s := s1) (s1 := s2)
                        (s2 := s3) (obj := obj) (r := .ok ())
                        hsr2 hkh2 hinv2 hpre2 hfresh2 hpb
                      have hckf : ¬ (cacheKeys = true) := by simp [hcacheKeys]
                      rw [if_neg hckf]
                      simp only [ScanKeyHeapOutcome]
                      exact KeyHeapFrame.trans hss1 hkh3

private theorem parseStringPlainConstruct_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s) (hcacheKeys : cacheKeys = false) :
    ScanKeyHeapOutcome s
      (parseStringPlainConstruct effects s cacheable cacheKeys high
        close bodyStart len body) := by
  unfold parseStringPlainConstruct
  by_cases hh : high = true
  · rw [if_pos hh]
    have hsrc := parseStringHighSource_keyHeap (effects := effects) heff
      s bodyStart close cacheKeys hinv hcacheKeys
    cases hres : parseStringHighSource effects s bodyStart close cacheKeys with
    | ok t =>
        simp only [hres] at hsrc ⊢
        simp only [ScanKeyHeapOutcome] at hsrc ⊢
        exact hsrc
    | error t e =>
        simp only [hres] at hsrc ⊢
        simp only [ScanKeyHeapOutcome] at hsrc ⊢
        exact hsrc
    | outOfFuel t =>
        simp only [hres] at hsrc ⊢
        simp only [ScanKeyHeapOutcome] at hsrc ⊢
  · rw [if_neg hh]
    cases hnew : effects.newAscii s body with
    | error f =>
        dsimp only
        cases hpb : effects.pushBuilt s (.error f) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                simp only [ScanKeyHeapOutcome]
                exact pushBuilt_errorBuilt_keyHeap (S := S)
                  (effects := effects) heff (s := s) (s' := s2)
                  (f := f) (r := .error f2) hinv hpb
            | ok u =>
                cases u
                dsimp only
                simp only [ScanKeyHeapOutcome]
                exact pushBuilt_errorBuilt_keyHeap (S := S)
                  (effects := effects) heff (s := s) (s' := s2)
                  (f := f) (r := .ok ()) hinv hpb
    | ok pair =>
        obtain ⟨s1, obj⟩ := pair
        dsimp only
        obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
          newAscii_ok_facts (effects := effects) heff (s := s)
            (s' := s1) hinv hnew
        have hkh1 := newAscii_ok_keyHeap (effects := effects) heff
          (s := s) (s' := s1) hinv hnew
        cases hpb : effects.pushBuilt s1 (.ok obj) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                simp only [ScanKeyHeapOutcome]
                exact constructor_pushBuilt_ok_keyHeap (S := S)
                  (effects := effects) heff (s := s) (s1 := s1)
                  (s2 := s2) (obj := obj) (r := .error f2)
                  hsr1 hkh1 hinv1 hpre1 hfresh1 hpb
            | ok u =>
                cases u
                dsimp only
                have hckf : ¬ (cacheKeys = true) := by simp [hcacheKeys]
                rw [if_neg hckf]
                simp only [ScanKeyHeapOutcome]
                exact constructor_pushBuilt_ok_keyHeap (S := S)
                  (effects := effects) heff (s := s) (s1 := s1)
                  (s2 := s2) (obj := obj) (r := .ok ())
                  hsr1 hkh1 hinv1 hpre1 hfresh1 hpb

private theorem stagedFinish_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (codes : List Nat) (o maxchar close : Nat)
    (hinv : ParserInv S s) :
    ScanKeyHeapOutcome s (stagedFinish effects s codes o maxchar close) := by
  unfold stagedFinish
  cases hnew : effects.newUnicodeFromCodes s codes o maxchar with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt s (.error f) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 =>
              dsimp only
              simp only [ScanKeyHeapOutcome]
              exact pushBuilt_errorBuilt_keyHeap (S := S) (effects := effects)
                heff (s := s) (s' := s2) (f := f) (r := .error f2) hinv hpb
          | ok u =>
              cases u
              dsimp only
              simp only [ScanKeyHeapOutcome]
              exact pushBuilt_errorBuilt_keyHeap (S := S) (effects := effects)
                heff (s := s) (s' := s2) (f := f) (r := .ok ()) hinv hpb
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      dsimp only
      obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
        newUnicodeFromCodes_ok_facts (effects := effects) heff
          (s := s) (s' := s1) hinv hnew
      have hkh1 := newUnicodeFromCodes_ok_keyHeap (effects := effects)
        heff (s := s) (s' := s1) hinv hnew
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 r2 =>
          cases r2 with
          | error f2 =>
              dsimp only
              simp only [ScanKeyHeapOutcome]
              exact constructor_pushBuilt_ok_keyHeap (S := S)
                (effects := effects) heff (s := s) (s1 := s1)
                (s2 := s2) (obj := obj) (r := .error f2)
                hsr1 hkh1 hinv1 hpre1 hfresh1 hpb
          | ok u =>
              cases u
              dsimp only
              simp only [ScanKeyHeapOutcome]
              exact constructor_pushBuilt_ok_keyHeap (S := S)
                (effects := effects) heff (s := s) (s1 := s1)
                (s2 := s2) (obj := obj) (r := .ok ())
                hsr1 hkh1 hinv1 hpre1 hfresh1 hpb

private theorem stagedDecodeAux_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (q bodyStart close : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat),
      ParserInv S s -> close ≤ s.n -> close - i < fuel ->
      ScanKeyHeapOutcome s
        (stagedDecodeAux effects q bodyStart close fuel s i o maxchar
          rawHigh codes) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes hinv hclose hfuel
      simp [stagedDecodeAux, ScanKeyHeapOutcome]
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes hinv hclose hfuel
      simp only [stagedDecodeAux]
      have hssBad : KeyHeapFrame s { s with sawHigh := true } :=
        KeyHeapFrame.of_same_parts rfl rfl rfl
      by_cases hge : i ≥ close
      · simp only [if_pos hge]
        by_cases hrh : rawHigh = true
        · simp only [if_pos hrh]
          cases hnon : ModelFused.bodyNonchar
              ({ s with sawHigh := true } : ParserState).doc bodyStart close with
          | some k =>
              simp only [hnon]
              exact ScanKeyHeapOutcome.congr_base hssBad
                (parserFailOutcome_scanKeyHeap { s with sawHigh := true }
                  sinkReasonNoncharacter k)
          | none =>
              simp only [hnon]
              have hinvS : ParserInv S { s with sawHigh := true } :=
                parserInv_set_sawHigh (S := S) hinv
              exact ScanKeyHeapOutcome.congr_base hssBad
                (stagedFinish_keyHeap (effects := effects) heff
                  { s with sawHigh := true } codes o maxchar close hinvS)
        · simp only [if_neg hrh]
          exact stagedFinish_keyHeap (effects := effects) heff s codes o maxchar
            close hinv
      · simp only [if_neg hge]
        by_cases hctrl : parserDocByte s i < 0x20
        · simp only [if_pos hctrl]
          exact parserFailOutcome_scanKeyHeap s sinkReasonControlCharacter i
        · simp only [if_neg hctrl]
          by_cases hbs : parserDocByte s i ≠ 0x5C
          · simp only [if_pos hbs]
            by_cases hascii : parserDocByte s i < 0x80
            · simp only [if_pos hascii]
              have hfuel' : close - (i + 1) < fuel := by omega
              exact ih s (i + 1) (o + 1)
                (Nat.max maxchar (parserDocByte s i).toNat) rawHigh
                (codes ++ [(parserDocByte s i).toNat]) hinv hclose hfuel'
            · simp only [if_neg hascii]
              cases hu : ModelFused.utf8Step s.doc i close with
              | none =>
                  simp only [hu]
                  exact ScanKeyHeapOutcome.congr_base hssBad
                    (parserFailOutcome_scanKeyHeap { s with sawHigh := true }
                      sinkReasonBadUtf8 s.n)
              | some pk =>
                  obtain ⟨cp, k⟩ := pk
                  simp only [hu]
                  have hk : k ≠ 0 := (ModelFused.utf8Step_forward hu).2.1
                  have hfuel' : close - (i + k) < fuel := by omega
                  exact ih s (i + k) (o + 1) (Nat.max maxchar cp) true
                    (codes ++ [cp]) hinv hclose hfuel'
          · simp only [if_neg hbs]
            try dsimp only
            by_cases hi1 : i + 1 ≥ s.n
            · simp only [if_pos hi1]
              exact parserFailOutcome_scanKeyHeap s sinkReasonUnexpectedEnd q
            · simp only [if_neg hi1]
              by_cases hue : parserDocByte s (i + 1) = 0x75
              · simp only [if_pos hue]
                cases hesc : parserStagedUnicodeEscape s q i (i + 1) with
                | error err =>
                    simp only [hesc]
                    obtain ⟨reason, off⟩ := err
                    exact parserFailOutcome_scanKeyHeap s reason off
                | ok pc =>
                    obtain ⟨cp, next⟩ := pc
                    simp only [hesc]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact parserFailOutcome_scanKeyHeap s sinkReasonNoncharacter i
                    · simp only [if_neg hnc]
                      have hnext := parserStagedUnicodeEscape_next hesc
                      have hfuel' : close - next < fuel := by omega
                      exact ih s next (o + 1) (Nat.max maxchar cp) rawHigh
                        (codes ++ [cp]) hinv hclose hfuel'
              · simp only [if_neg hue]
                try dsimp only
                generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt
                cases hcp_val : cpOpt with
                | none =>
                    simp only [hcp_val]
                    exact parserFailOutcome_scanKeyHeap s sinkReasonBadEscape i
                | some cp =>
                    simp only [hcp_val]
                    have hfuel' : close - (i + 1 + 1) < fuel := by omega
                    exact ih s (i + 1 + 1) (o + 1) (Nat.max maxchar cp)
                      rawHigh (codes ++ [cp]) hinv hclose hfuel'

private theorem parseEscapedStagedSource_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q bodyStart close : Nat)
    (hinv : ParserInv S s) (hclose : close ≤ s.n) :
    ScanKeyHeapOutcome s
      (parseEscapedStagedSource effects s q bodyStart close) := by
  unfold parseEscapedStagedSource
  dsimp only
  by_cases hsmall : close - bodyStart + 1 ≤ 64
  · simp only [if_pos hsmall]
    have hfuel : close - bodyStart < s.n + 1 := by omega
    exact stagedDecodeAux_keyHeap (effects := effects) heff q bodyStart close
      (s.n + 1) s bodyStart 0 0 false [] hinv hclose hfuel
  · simp only [if_neg hsmall]
    cases hcb : codeBufSource effects.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len' scratch' mem' =>
        dsimp only
        have hA := heff.alloc_admissible
        have hcbi := codeBufSource_parserInv (S := S) (A := effects.A)
          hA (s := s) hinv hcb
        dsimp only at hcbi
        rcases hcbi with ⟨hinv1, -, -, -⟩
        let s1 : ParserState :=
          { s with mem := mem',
                   snk := { s.snk with base :=
                     { s.snk.base with scratch := scratch' } } }
        have hclose1 : close ≤ s1.n := hclose
        have hfuel : close - bodyStart < s.n + 1 := by omega
        have hss1 : KeyHeapFrame s s1 := KeyHeapFrame.of_same_parts rfl rfl rfl
        exact ScanKeyHeapOutcome.congr_base hss1
          (stagedDecodeAux_keyHeap (effects := effects) heff q bodyStart close
            (s.n + 1) s1 bodyStart 0 0 false [] hinv1 hclose1 hfuel)
    | fail mem' =>
        dsimp only
        simp only [ScanKeyHeapOutcome]
        exact KeyHeapFrame.of_same_parts rfl rfl rfl
    | alignmentFault =>
        dsimp only
        simp only [ScanKeyHeapOutcome]
        exact KeyHeapFrame.refl s
    | overflow =>
        dsimp only
        simp only [ScanKeyHeapOutcome]
        exact KeyHeapFrame.refl s

private theorem parseStringPlainAfterFind_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s1 : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s1) (hcacheKeys : cacheKeys = false) :
    ScanKeyHeapOutcome s1
      (parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainAfterFind
  dsimp only
  have hgate :
      ¬ ((cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true) := by
    simp [hcacheKeys]
  rw [if_neg hgate]
  exact parseStringPlainConstruct_keyHeap (effects := effects) heff s1
    cacheable cacheKeys high close bodyStart len body hinv hcacheKeys

private theorem parseStringPlainSource_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s0 : ParserState) (cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s0) (hcacheKeys : cacheKeys = false) :
    ScanKeyHeapOutcome s0
      (parseStringPlainSource effects s0 cacheKeys high close bodyStart len
        body) := by
  unfold parseStringPlainSource
  dsimp only
  have hcond :
      ¬((if cacheKeys = true then
            decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
          else false) = true) := by
    simp [hcacheKeys]
  rw [if_neg hcond]
  exact parseStringPlainAfterFind_keyHeap (effects := effects) heff s0
    (if cacheKeys = true then
      decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
    else false)
    cacheKeys high close bodyStart len body hinv hcacheKeys

private theorem parseStringSource_false_keyHeap {S : Singletons}
    (effects : ParserStringEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s) :
    match parseStringSource effects s false with
    | .ok t => KeyHeapFrame s t
    | .error t _ => KeyHeapFrame s t
    | .outOfFuel _ => True := by
  unfold parseStringSource
  dsimp only
  cases hs : parserStringScanSource effects s s.i with
  | accepted s' =>
      simp only [hs]
      have hscan := parserStringScanSource_keyHeap (effects := effects)
        hSpec s s.i hinv
      rw [hs] at hscan
      simpa [ParserStringScanKeyHeap] using hscan
  | error s' e =>
      simp only [hs]
      have hscan := parserStringScanSource_keyHeap (effects := effects)
        hSpec s s.i hinv
      rw [hs] at hscan
      simpa [ParserStringScanKeyHeap, ScanKeyHeapOutcome] using hscan
  | done s0 close special high =>
      simp only [hs]
      have hscan := parserStringScanSource_keyHeap (effects := effects)
        hSpec s s.i hinv
      rw [hs] at hscan
      have hss0 : KeyHeapFrame s s0 := by
        simpa [ParserStringScanKeyHeap] using hscan
      have hshape := parserStringScanSource_shape (effects := effects) hSpec
        s s.i hinv
      rw [hs] at hshape
      rcases hshape with ⟨hsrDone, hinv0, hdocEq, hnEq, hstart, hcloseScan⟩
      have hclosele : close ≤ s0.n := by
        have h0n : s0.n = s.n := hnEq
        omega
      by_cases hspecial : ¬ special
      · rw [if_pos hspecial]
        have hplain := parseStringPlainSource_keyHeap (effects := effects) hSpec
          s0 false high close (s.i + 1) (close - (s.i + 1))
          (parserBodyBytes s0 (s.i + 1) close) hinv0 rfl
        exact ScanKeyHeapOutcome.congr_base hss0 hplain
      · rw [if_neg hspecial]
        have hstg := parseEscapedStagedSource_keyHeap (effects := effects) hSpec
          s0 s.i (s.i + 1) close hinv0 hclosele
        exact ScanKeyHeapOutcome.congr_base hss0 hstg

/-- Successful and error outcomes of `parseStringSource` with
`cacheKeys = false` preserve both the global and receiver-local key caches and
the heap objects those caches point at, hence `ParserKeyCacheContent`. -/
theorem parseStringSource_keyCacheContent {S : Singletons}
    (effects : ParserStringEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s) :
    match parseStringSource effects s false with
    | .ok t => ParserKeyCacheFrame s t ∧ ParserKeyCacheContent t
    | .error t _ => ParserKeyCacheFrame s t ∧ ParserKeyCacheContent t
    | .outOfFuel _ => False := by
  cases r : parseStringSource effects s false with
  | outOfFuel t =>
      have hshape := parseStringSource_stack_shape (S := S) (A := effects.A)
        (E := effects.E) hSpec.alloc_admissible hSpec.env_layout.1
        (effects := effects) hSpec hinv false
      rw [r] at hshape
      exact hshape
  | ok t =>
      have hkh := parseStringSource_false_keyHeap effects hSpec s hinv
      rw [r] at hkh
      unfold KeyHeapFrame at hkh
      rcases hkh with ⟨hframe, hheap⟩
      exact ⟨hframe, ParserKeyCacheContent.of_keyCacheFrame hcontent hheap hframe⟩
  | error t e =>
      have hkh := parseStringSource_false_keyHeap effects hSpec s hinv
      rw [r] at hkh
      unfold KeyHeapFrame at hkh
      rcases hkh with ⟨hframe, hheap⟩
      exact ⟨hframe, ParserKeyCacheContent.of_keyCacheFrame hcontent hheap hframe⟩

theorem parseStringSource_keyCacheContent_of_false {S : Singletons}
    (effects : ParserStringEffects S) (hSpec : effects.Spec S)
    (s : ParserState) (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s) {cacheKeys : Bool}
    (hcacheKeys : cacheKeys = false) (r : ScanOutcome ParserState)
    (h : parseStringSource effects s cacheKeys = r) :
    match r with
    | .ok t => ParserKeyCacheFrame s t ∧ ParserKeyCacheContent t
    | .error t _ => ParserKeyCacheFrame s t ∧ ParserKeyCacheContent t
    | .outOfFuel _ => False := by
  subst cacheKeys
  have hm := parseStringSource_keyCacheContent effects hSpec s hinv hcontent
  cases r with
  | ok t => simpa [h] using hm
  | error t e => simpa [h] using hm
  | outOfFuel st => simpa [h] using hm

/-! ## General key-cache content preservation (`cacheKeys = true`) -/

private theorem keyCacheSetAt_getD_other_local {α : Type}
    (xs : List α) (i j : Nat) (v d : α) (h : j ≠ i) :
    (keyCacheSetAt xs i v).getD j d = xs.getD j d := by
  induction xs generalizing i j with
  | nil => cases i <;> cases j <;> rfl
  | cons a rest ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl h
          | succ m => simp [keyCacheSetAt, List.getD]
      | succ n =>
          cases j with
          | zero => simp [keyCacheSetAt, List.getD]
          | succ m =>
              have hm : m ≠ n := by
                intro hh
                exact h (by simp [hh])
              simp only [keyCacheSetAt, List.getD]
              exact ih n m hm

private theorem keyCacheSetSingle_getD_other_local {kc : GlobalKeyCache}
    {b i : Nat} {obj o : ObjId} (hne : i ≠ b)
    (h : (keyCacheSetSingle kc b obj).single.getD i none = some o) :
    kc.single.getD i none = some o := by
  unfold keyCacheSetSingle at h
  dsimp only at h
  rw [keyCacheSetAt_getD_other_local kc.single b i (some obj) none hne] at h
  exact h

private theorem keyCacheTableUpdate_mem_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj : ObjId} {slot : KeyCacheSlot}
    (h : slot ∈ (keyCacheStoreTableUpdate kc bytes len obj).table) :
    slot ∈ kc.table ∨
      slot = { obj := some obj, len := len, hash := keyCacheHash bytes len,
               bytes := bytes.take len ++
                 (keyCacheTableSlot kc
                   (keyCacheSlotOfHash (keyCacheHash bytes len))).bytes.drop len } := by
  unfold keyCacheStoreTableUpdate keyCacheSetTableSlot at h
  dsimp only at h
  rcases keyCacheSetAt_mem h with hv | hm
  · exact Or.inr hv
  · exact Or.inl hm

private theorem table_slot_obj_mem_ids_local {kc : GlobalKeyCache}
    {slot : KeyCacheSlot} {o : ObjId}
    (hmem : slot ∈ kc.table) (hobj : slot.obj = some o) : o ∈ kc.ids := by
  unfold GlobalKeyCache.ids GlobalKeyCache.tableIds
  apply List.mem_append.mpr
  apply Or.inl
  rw [List.mem_filterMap]
  exact ⟨slot, hmem, by simp [KeyCacheSlot.objId, hobj]⟩

private theorem keyCacheSetAt_mem_ids_local {kc : GlobalKeyCache}
    {b : Nat} {obj o : ObjId}
    (h : o ∈ (keyCacheSetSingle kc b obj).ids) :
    o = obj ∨ o ∈ kc.ids := by
  unfold GlobalKeyCache.ids at h ⊢
  rw [List.mem_append] at h
  rcases h with htable | hsingle
  · right
    rw [List.mem_append]
    exact Or.inl (by
      simpa only [keyCacheSetSingle, GlobalKeyCache.tableIds] using htable)
  · simp only [keyCacheSetSingle, GlobalKeyCache.singleIds] at hsingle
    rw [List.mem_filterMap] at hsingle
    rcases hsingle with ⟨a, ha, hfa⟩
    rcases keyCacheSetAt_mem ha with rfl | hmem
    · left
      have ho : obj = o := by
        simpa using hfa
      exact ho.symm
    · right
      rw [List.mem_append]
      right
      unfold GlobalKeyCache.singleIds
      rw [List.mem_filterMap]
      exact ⟨a, hmem, hfa⟩

private theorem keyCacheTableUpdate_mem_ids_local {kc : GlobalKeyCache}
    {bytes : List UInt8} {len : Nat} {obj o : ObjId}
    (h : o ∈ (keyCacheStoreTableUpdate kc bytes len obj).ids) :
    o = obj ∨ o ∈ kc.ids := by
  unfold GlobalKeyCache.ids at h ⊢
  rw [List.mem_append] at h
  rcases h with htable | hsingle
  · unfold keyCacheStoreTableUpdate keyCacheSetTableSlot at htable
    dsimp only at htable
    unfold GlobalKeyCache.tableIds at htable
    rw [List.mem_filterMap] at htable
    rcases htable with ⟨slot, hslot, hfa⟩
    rcases keyCacheSetAt_mem hslot with rfl | hmem
    · left
      have ho : obj = o := by
        simpa [KeyCacheSlot.objId] using hfa
      exact ho.symm
    · right
      rw [List.mem_append]
      left
      unfold GlobalKeyCache.tableIds
      rw [List.mem_filterMap]
      exact ⟨slot, hmem, hfa⟩
  · right
    rw [List.mem_append]
    exact Or.inr (by
      simpa only [keyCacheStoreTableUpdate, keyCacheSetTableSlot,
        GlobalKeyCache.singleIds] using hsingle)

private theorem slotUpdate_filterMap_mem_local (slots : List (Option KeyEntry))
    (idx : Nat) (v : Option KeyEntry) (e : KeyEntry)
    (h : e ∈ (slotUpdate slots idx v).filterMap id) :
    e ∈ slots.filterMap id ∨ v = some e := by
  induction slots generalizing idx with
  | nil => simp [slotUpdate] at h
  | cons x xs ih =>
      cases idx with
      | zero =>
          simp only [slotUpdate, List.mem_filterMap] at h
          rcases h with ⟨a, ha, hfa⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hmem
          · right
            simpa using hfa
          · left
            rw [List.mem_filterMap]
            exact ⟨a, List.mem_cons_of_mem x hmem, hfa⟩
      | succ n =>
          simp only [slotUpdate, List.mem_filterMap] at h
          rcases h with ⟨a, ha, hfa⟩
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hmem
          · left
            rw [List.mem_filterMap]
            exact ⟨a, by simp, hfa⟩
          · have hrec : e ∈ (slotUpdate xs n v).filterMap id := by
              rw [List.mem_filterMap]
              exact ⟨a, hmem, hfa⟩
            rcases ih n hrec with hmem' | hv
            · left
              rw [List.mem_filterMap]
              rcases List.mem_filterMap.mp hmem' with ⟨b, hb, hfb⟩
              exact ⟨b, List.mem_cons_of_mem x hb, hfb⟩
            · right
              exact hv

private theorem keyCacheInsert_filterMap_mem_local {kc : KeyCacheState}
    {slot : Nat} {entry e : KeyEntry}
    (h : e ∈ (keyCacheInsert kc slot entry).slots.filterMap id) :
    e ∈ kc.slots.filterMap id ∨ e = entry := by
  unfold keyCacheInsert at h
  dsimp only at h
  rcases slotUpdate_filterMap_mem_local kc.slots slot (some entry) e h with hmem | hv
  · exact Or.inl hmem
  · right
    injection hv with hEq
    exact hEq.symm

private theorem keyCacheLookupAux_slots_local (bytes : List UInt8)
    (len : Nat) (kc : KeyCacheState) (slot fuel : Nat) :
    (keyCacheLookupAux bytes len kc slot fuel).2.slots = kc.slots := by
  induction fuel generalizing slot with
  | zero => rfl
  | succ fuel ih =>
      unfold keyCacheLookupAux
      generalize hget : cacheSlot kc.slots slot = c
      cases c with
      | none =>
          by_cases hload : keyCacheMaxLoad ≤ kc.used
          · by_cases hd : keyCacheDisableAfter ≤ kc.missStreak + 1
            · simp [recordCacheMiss, hload, hd]
            · simp [recordCacheMiss, hload, hd]
          · simp [hload]
      | some e =>
          by_cases hmatch : e.matchesB bytes len = true
          · simp [hmatch]
          · simp only [hmatch, ite_false]
            exact ih ((slot + 1) % MemoryBridge.keyCacheSlots)

private theorem FusedFindKeyDenotes_local_slots {st : FusedBuilderState}
    {bytes : List UInt8} {len : Nat} :
    match st.keyCache with
    | none => (FusedFindKeyDenotes st bytes len).2.keyCache = none
    | some kc =>
        ∃ kc', (FusedFindKeyDenotes st bytes len).2.keyCache = some kc' ∧
          kc'.slots = kc.slots := by
  unfold FusedFindKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    cases hk : st.keyCache with
    | none => simp [hk]
    | some kc => exact ⟨kc, rfl, rfl⟩
  · rw [if_neg hgate]
    cases hk : st.keyCache with
    | none =>
        simp [hk, FusedSetKeyCache]
    | some kc =>
        by_cases hd : kc.disabled
        · simp [hk, hd, FusedSetKeyCache]
        · simp only [hk, if_neg hd]
          refine ⟨(keyCacheLookupAux bytes len kc (keyHashSlot bytes len)
            MemoryBridge.keyCacheSlots).2, ?_, ?_⟩
          · simp [FusedSetKeyCache]
          · exact keyCacheLookupAux_slots_local bytes len kc
              (keyHashSlot bytes len) MemoryBridge.keyCacheSlots

private theorem FusedFindKeyDenotes_refs_eq (st : FusedBuilderState)
    (bytes : List UInt8) (len : Nat) :
    (FusedFindKeyDenotes st bytes len).2.refs = st.refs := by
  unfold FusedFindKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
  · rw [if_neg hgate]
    cases hk : st.keyCache with
    | none => rfl
    | some kc =>
        by_cases hd : kc.disabled
        · simp [hk, hd]
        · simp [hk, hd, FusedSetKeyCache]

private theorem FusedFindKeyDenotes_state_keyCacheContent
    {s : ParserState} {bytes : List UInt8} {len : Nat}
    (hcontent : ParserKeyCacheContent s) :
    ParserKeyCacheContent
      { s with snk := { s.snk with base :=
        (FusedFindKeyDenotes s.snk.base bytes len).2 } } := by
  unfold ParserKeyCacheContent at hcontent ⊢
  rcases hcontent with ⟨hsingle, htable, hlocal⟩
  have hrefs := FusedFindKeyDenotes_refs_eq s.snk.base bytes len
  refine ⟨?_, ?_, ?_⟩
  · intro i o hget
    have hget' : s.keyCache.single.getD i none = some o := by simpa using hget
    rcases hsingle i o hget' with ⟨c, ps, hlook, hobj, hpts, hbn⟩
    exact ⟨c, ps, by simpa [hrefs] using hlook, hobj, hpts, hbn⟩
  · intro slot hmem o hobj
    have hmem' : slot ∈ s.keyCache.table := by simpa using hmem
    rcases htable slot hmem' o hobj with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
    exact ⟨c, ps, by simpa [hrefs] using hlook, hobjc, hpts, hbn⟩
  · cases hk : s.snk.base.keyCache with
    | none =>
        have hnone : (FusedFindKeyDenotes s.snk.base bytes len).2.keyCache = none := by
          have h := FusedFindKeyDenotes_local_slots (st := s.snk.base)
            (bytes := bytes) (len := len)
          simpa [hk] using h
        simp [hnone]
    | some kc =>
        have hsome : ∃ kc',
            (FusedFindKeyDenotes s.snk.base bytes len).2.keyCache = some kc' ∧
              kc'.slots = kc.slots := by
          have h := FusedFindKeyDenotes_local_slots (st := s.snk.base)
            (bytes := bytes) (len := len)
          simpa [hk] using h
        rcases hsome with ⟨kc', hkc', hslots⟩
        simp only [hkc']
        intro e he
        have heOld : e ∈ kc.slots.filterMap id := by
          rw [← hslots]
          exact he
        have hlocalKc : ∀ e : KeyEntry, e ∈ kc.slots.filterMap id →
            ∃ (c : HeapObject) (ps : PyStr),
              s.snk.base.refs.inv.heap.lookup e.obj = some c ∧
              c.obj = .str ps ∧
              parserKeyBytesCodePoints? (e.bytes.take e.len) = some ps.codePoints ∧
              ModelFused.bodyNonchar (ByteString.literal (e.bytes.take e.len))
                0 e.len = none := by
          simp only [hk] at hlocal
          exact hlocal
        rcases hlocalKc e heOld with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
        exact ⟨c, ps, by simpa [hrefs] using hlook, hobjc, hpts, hbn⟩

private def FusedKeyCacheLocalContent (st : FusedBuilderState) : Prop :=
  match st.keyCache with
  | none => True
  | some kc =>
      ∀ e : KeyEntry, e ∈ kc.slots.filterMap id →
        ∃ (c : HeapObject) (ps : PyStr),
          st.refs.inv.heap.lookup e.obj = some c ∧
          c.obj = .str ps ∧
          parserKeyBytesCodePoints? (e.bytes.take e.len) = some ps.codePoints ∧
          ModelFused.bodyNonchar (ByteString.literal (e.bytes.take e.len))
            0 e.len = none

private theorem replicate_none_filterMap_local (n : Nat) :
    (List.replicate n (none : Option KeyEntry)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate, List.filterMap, ih]

private theorem FusedKeyCacheDenotes_some_facts {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {kc : KeyCacheState} {st1 : FusedBuilderState} {m1 : Mem}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1))
    (hlocal : FusedKeyCacheLocalContent st) :
    FusedKeyCacheLocalContent st1 ∧ st1.keyCache = some kc := by
  unfold FusedKeyCacheDenotes at h
  cases hk : st.keyCache with
  | some kc0 =>
      simp only [hk] at h
      injection h with hpair
      injection hpair with hkc hrest
      injection hrest with hst1 hm1
      rw [← hst1, ← hkc]
      exact ⟨hlocal, hk⟩
  | none =>
      simp only [hk] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | ok ptr n m' =>
          cases ptr with
          | none => simp only [hs] at h; cases h
          | some p =>
              cases n with
              | zero => simp only [hs] at h; cases h
              | succ n' =>
                  cases n' with
                  | zero =>
                      simp only [hs] at h
                      injection h with hpair
                      injection hpair with hkc hrest
                      injection hrest with hst1 hm1
                      rw [← hst1, ← hkc]
                      refine ⟨?_, ?_⟩
                      · unfold FusedKeyCacheLocalContent FusedSetKeyCache
                        dsimp only
                        simp [emptyKeyCacheState, replicate_none_filterMap_local]
                      · unfold FusedSetKeyCache
                        rfl
                  | succ k => simp only [hs] at h; cases h
      | fail m' => simp only [hs] at h; cases h

private theorem FusedKeyCacheDenotes_refs_eq {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {kc : KeyCacheState} {st1 : FusedBuilderState} {m1 : Mem}
    (h : FusedKeyCacheDenotes A m st elemSize = some (kc, st1, m1)) :
    st1.refs = st.refs := by
  unfold FusedKeyCacheDenotes at h
  cases hk : st.keyCache with
  | some kc0 =>
      simp only [hk] at h
      injection h with hpair
      injection hpair with _ hrest
      injection hrest with hst1 _
      rw [← hst1]
  | none =>
      simp only [hk] at h
      cases hs : sliceAlloc A m elemSize 1 with
      | ok ptr n m' =>
          cases ptr with
          | none => simp only [hs] at h; cases h
          | some p =>
              cases n with
              | zero => simp only [hs] at h; cases h
              | succ n' =>
                  cases n' with
                  | zero =>
                      simp only [hs] at h
                      injection h with hpair
                      injection hpair with _ hrest
                      injection hrest with hst1 _
                      rw [← hst1]
                      rfl
                  | succ k => simp only [hs] at h; cases h
      | fail m' => simp only [hs] at h; cases h

private theorem retainCachedModel_heapObj_local (s : Invocation) (o : ObjId)
    (x : ObjId) (c : HeapObject) (hx : s.heap.lookup x = some c) :
    ∃ c' : HeapObject,
      (s.retainCachedModel o).heap.lookup x = some c' ∧ c'.obj = c.obj := by
  unfold Invocation.retainCachedModel
  cases hl : s.heap.lookup o with
  | none =>
      simp only [hl]
      exact ⟨c, hx, rfl⟩
  | some e =>
      dsimp only
      by_cases himm : e.immortal = true
      · rw [if_pos himm]
        exact ⟨c, hx, rfl⟩
      · rw [if_neg himm]
        unfold Invocation.acquire
        refine ⟨if x = o then { c with refcnt := c.refcnt + 1 } else c, ?_, ?_⟩
        · exact Heap.lookup_incRef_map_some (h := s.heap) (o := o) (x := x) hx
        · by_cases hxo : x = o <;> simp [hxo]

private theorem FusedRememberKeyDenotes_heapObj_local {A : AllocOp}
    {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (x : ObjId) (c : HeapObject)
    (hx : st.refs.inv.heap.lookup x = some c) :
    ∃ c' : HeapObject,
      (FusedRememberKeyDenotes A m st elemSize bytes len obj).1.refs.inv.heap.lookup x =
        some c' ∧ c'.obj = c.obj := by
  unfold FusedRememberKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact ⟨c, hx, rfl⟩
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp only [hden]
        exact ⟨c, hx, rfl⟩
    | some triple =>
        rcases triple with ⟨kc, st1, m1⟩
        simp only [hden]
        have hrefs := FusedKeyCacheDenotes_refs_eq hden
        have hx1 : st1.refs.inv.heap.lookup x = some c := by
          rw [hrefs]
          exact hx
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact ⟨c, hx1, rfl⟩
        · rw [if_neg hblocked]
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind]
              exact ⟨c, hx1, rfl⟩
          | some slot =>
              simp only [hfind]
              rcases retainCachedModel_heapObj_local st1.refs.inv obj x c hx1 with
                ⟨c', hc', hobj⟩
              exact ⟨c', by
                simpa [fusedRememberInsertState, FusedSetKeyCache] using hc', hobj⟩

private theorem FusedRememberKeyDenotes_localContent {S : Singletons}
    {A : AllocOp} {m : Mem} {st : FusedBuilderState} {elemSize : Nat}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hA : A.Admissible) (hwf : m.WF) (hvalid : FusedBuilderValid S m st)
    (hlocal : FusedKeyCacheLocalContent st)
    (hobj : ∃ c ps, st.refs.inv.heap.lookup obj = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len =
        none) :
    FusedKeyCacheLocalContent
      (FusedRememberKeyDenotes A m st elemSize bytes len obj).1 := by
  unfold FusedRememberKeyDenotes
  by_cases hgate : ¬ st.cacheEnabled ∨ keyCacheMaxKey < len
  · rw [if_pos hgate]
    exact hlocal
  · rw [if_neg hgate]
    cases hden : FusedKeyCacheDenotes A m st elemSize with
    | none =>
        simp only [hden]
        exact hlocal
    | some triple =>
        rcases triple with ⟨kc, st1, m1⟩
        simp only [hden]
        obtain ⟨hlocal1, hkey1⟩ :=
          FusedKeyCacheDenotes_some_facts hden hlocal
        have hrefs := FusedKeyCacheDenotes_refs_eq hden
        by_cases hblocked : kc.disabled = true ∨ keyCacheMaxLoad ≤ kc.used
        · rw [if_pos hblocked]
          exact hlocal1
        · rw [if_neg hblocked]
          cases hfind : findEmptySlot? kc.slots (keyHashSlot bytes len) with
          | none =>
              simp only [hfind]
              exact hlocal1
          | some slot =>
              simp only [hfind]
              have hlocalKc : ∀ e : KeyEntry, e ∈ kc.slots.filterMap id →
                  ∃ (c : HeapObject) (ps : PyStr),
                    st1.refs.inv.heap.lookup e.obj = some c ∧
                    c.obj = .str ps ∧
                    parserKeyBytesCodePoints? (e.bytes.take e.len) =
                      some ps.codePoints ∧
                    ModelFused.bodyNonchar
                      (ByteString.literal (e.bytes.take e.len)) 0 e.len =
                      none := by
                simpa [FusedKeyCacheLocalContent, hkey1] using hlocal1
              have hobj1 : ∃ c ps, st1.refs.inv.heap.lookup obj = some c ∧
                  c.obj = .str ps ∧
                  parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
                  ModelFused.bodyNonchar (ByteString.literal (bytes.take len))
                    0 len = none := by
                rcases hobj with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
                exact ⟨c, ps, by rw [hrefs]; exact hlook, hobjc, hpts, hbn⟩
              unfold FusedKeyCacheLocalContent
              simp only [fusedRememberInsertState, FusedSetKeyCache]
              intro e he
              have heMem := keyCacheInsert_filterMap_mem_local
                (kc := kc) (slot := slot)
                (entry := rememberKeyEntry bytes len obj) (e := e) he
              rcases heMem with hmem | rfl
              · rcases hlocalKc e hmem with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
                rcases retainCachedModel_heapObj_local st1.refs.inv obj e.obj c hlook with
                  ⟨c', hlook', hobj'⟩
                exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hbn⟩
              · rcases hobj1 with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
                rcases retainCachedModel_heapObj_local st1.refs.inv obj obj c hlook with
                  ⟨c', hlook', hobj'⟩
                have htake : (bytes.take len).take len = bytes.take len := by
                  rw [List.take_take, Nat.min_self]
                refine ⟨c', ps, hlook', ?_, ?_, ?_⟩
                · rw [hobj']; exact hobjc
                · simpa [rememberKeyEntry, htake] using hpts
                · simpa [rememberKeyEntry, htake] using hbn

theorem parserRememberKeyInv_keyCacheContent {S : Singletons}
    {A : AllocOp} {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hA : A.Admissible) (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s)
    (hdec : ∃ c ps, s.snk.base.refs.inv.heap.lookup obj = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len =
        none) :
    ParserKeyCacheContent (parserRememberKeyInv A s bytes len obj) := by
  unfold ParserKeyCacheContent at hcontent ⊢
  rcases hcontent with ⟨hsingle, htable, hlocal⟩
  let out := FusedRememberKeyDenotes A s.mem s.snk.base s.snk.cacheElemSize
    bytes len obj
  have hlocalF : FusedKeyCacheLocalContent s.snk.base := by
    unfold FusedKeyCacheLocalContent
    cases hk : s.snk.base.keyCache with
    | none => simp [hk]
    | some kc =>
        simp only [hk] at hlocal ⊢
        exact hlocal
  have hlocalOut : FusedKeyCacheLocalContent out.1 :=
    FusedRememberKeyDenotes_localContent (S := S) hA hinv.dom.wf hinv.dom.valid
      hlocalF hdec
  have hheapObj : ∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject, out.1.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
    intro x c hx
    exact FusedRememberKeyDenotes_heapObj_local x c hx
  refine ⟨?_, ?_, ?_⟩
  · intro i o hget
    have hget' : s.keyCache.single.getD i none = some o := by
      simpa [parserRememberKeyInv] using hget
    rcases hsingle i o hget' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
    rcases hheapObj o c hlook with ⟨c', hlook', hobj'⟩
    exact ⟨c', ps, by simpa [parserRememberKeyInv, out] using hlook',
      by rw [hobj']; exact hobjc, hpts, hbn⟩
  · intro slot hmem o hobj
    have hmem' : slot ∈ s.keyCache.table := by
      simpa [parserRememberKeyInv] using hmem
    have hobj' : slot.obj = some o := by
      simpa [parserRememberKeyInv] using hobj
    rcases htable slot hmem' o hobj' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
    rcases hheapObj o c hlook with ⟨c', hlook', hobj''⟩
    exact ⟨c', ps, by simpa [parserRememberKeyInv, out] using hlook',
      by rw [hobj'']; exact hobjc, hpts, hbn⟩
  ·
    have hbaseEq : (parserRememberKeyInv A s bytes len obj).snk.base = out.1 := rfl
    rw [hbaseEq]
    unfold FusedKeyCacheLocalContent at hlocalOut
    cases hk : out.1.keyCache with
    | none =>
        simp only [hk] at hlocalOut ⊢
    | some kc =>
        simp only [hk] at hlocalOut ⊢
        exact hlocalOut

private theorem getD_some_lt_length_local {α : Type} {l : List (Option α)}
    {i : Nat} {v : α} (h : l.getD i none = some v) :
    i < l.length := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hget : l[i]? with
  | none =>
      rw [hget] at h
      cases h
  | some x =>
      exact (List.getElem?_eq_some_iff.mp hget).1

private theorem heapEvict_lookup_of_global_live {S : Singletons}
    {s t : ParserState} {bytes : List UInt8} {len : Nat}
    (hev : HeapEvictPres s t bytes len)
    (hvalid : KeyCacheValid S t.keyCache t.snk.base.refs.inv)
    {x : ObjId} {c : HeapObject}
    (hlook : s.snk.base.refs.inv.heap.lookup x = some c)
    (hmem : x ∈ t.keyCache.ids) :
    ∃ c' : HeapObject,
      t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  rcases hev x c hlook with h | ⟨hnone, _, _, _⟩
  · exact h
  · exfalso
    have hl := hvalid.live x hmem
    simp [Heap.live, hnone] at hl

private theorem heapEvict_lookup_of_tracked {S : Singletons}
    {s t : ParserState} {bytes : List UInt8} {len : Nat}
    (hinv : ParserInv S s) (hev : HeapEvictPres s t bytes len)
    {x : ObjId} {c : HeapObject}
    (hlook : s.snk.base.refs.inv.heap.lookup x = some c)
    (htrack : x ∈ s.snk.trackedIds) :
    ∃ c' : HeapObject,
      t.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj := by
  rcases hev x c hlook with h | ⟨hnone, hown1, old, hold, hxold⟩
  · exact h
  · exfalso
    have hmemIds : x ∈ s.keyCache.ids := by
      rw [hxold]
      exact keyCacheStoreOld_mem_ids_local hinv.keyCacheValid.single_len
        hinv.keyCacheValid.table_len hold
    have hposK := List.occurs_pos_of_mem hmemIds
    have hposT : 0 < s.snk.trackedOccurs x := by
      simpa [FusedDomState.trackedOccurs] using List.occurs_pos_of_mem htrack
    have hcomb := hinv.combinedOwned x
    omega

private theorem cacheStore_local_content_preserved {S : Singletons}
    {s t : ParserState} {bytes : List UInt8} {len : Nat}
    (hinv : ParserInv S s) (hlocal : FusedKeyCacheLocalContent s.snk.base)
    (hev : HeapEvictPres s t bytes len)
    (hkeyloc : t.snk.base.keyCache = s.snk.base.keyCache) :
    FusedKeyCacheLocalContent t.snk.base := by
  unfold FusedKeyCacheLocalContent at hlocal ⊢
  rw [hkeyloc]
  cases hk : s.snk.base.keyCache with
  | none =>
      simp only [hk] at hlocal ⊢
  | some kc =>
      simp only [hk] at hlocal ⊢
      intro e he
      have hmemKc : e.obj ∈ kc.ids := by
        rw [KeyCacheState.ids_eq_map]
        exact List.mem_map.mpr ⟨e, he, rfl⟩
      have htrack : e.obj ∈ s.snk.trackedIds := by
        unfold FusedDomState.trackedIds
        simp only [hk]
        rw [List.mem_append]
        right
        exact hmemKc
      rcases hlocal e he with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
      rcases heapEvict_lookup_of_tracked hinv hev hlook htrack with
        ⟨c', hlook', hobj'⟩
      exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hbn⟩

private theorem utf8Reads_literal_ascii (l : List UInt8)
    (h : ∀ b ∈ l, b < 0x80) :
    Utf8Reads (ByteString.literal l) (l.map (fun b => b.toNat)) := by
  induction l with
  | nil => exact Utf8Reads.nil
  | cons b rest ih =>
      have hb : b < 0x80 := h b (by simp)
      have hrest : ∀ x ∈ rest, x < 0x80 := fun x hx => h x (by simp [hx])
      rw [ByteString.literal_cons]
      exact Utf8Reads.cons (Utf8Char.one hb) (by simpa using ih hrest)

private theorem parserKeyBytesCodePoints?_ascii (bytes : List UInt8)
    (h : ∀ b ∈ bytes, b.toNat ≤ 0x7F) :
    parserKeyBytesCodePoints? bytes = some (bytes.map (fun b => b.toNat)) := by
  unfold parserKeyBytesCodePoints?
  have hlt : ∀ b ∈ bytes, b < 0x80 := by
    intro b hb
    rw [UInt8.lt_iff_toNat_lt]
    have h128 : (0x80 : UInt8).toNat = 128 := by decide
    rw [h128]
    have hb' : b.toNat ≤ 127 := by simpa using h b hb
    omega
  have hreads := utf8Reads_literal_ascii bytes hlt
  have htake : (ByteString.literal bytes).take bytes.length =
      ByteString.literal bytes := by
    apply ByteString.eq_of_toList_eq
    simp [ByteString.toList_take, ByteString.toList_literal]
  have hto : bytes.length ≤ (ByteString.literal bytes).length := by
    simp [ByteString.length_eq_size, ByteString.size_literal]
  have hrhs :
      Utf8Reads (((ByteString.literal bytes).drop 0).take (bytes.length - 0))
        (bytes.map (fun b => b.toNat)) := by
    simpa [ByteString.drop_zero, htake] using hreads
  exact (ModelFused.decodeBody_spec_fixed (ByteString.literal bytes) 0
    bytes.length (bytes.map (fun b => b.toNat)) hto).mpr hrhs

private theorem bodyNonchar_literal_none_of_ascii (bytes : List UInt8)
    (h : ∀ b ∈ bytes, b.toNat ≤ 0x7F) :
    ModelFused.bodyNonchar (ByteString.literal bytes) 0 bytes.length = none := by
  have hdec : ModelFused.decodeBody (ByteString.literal bytes) 0 bytes.length =
      some (bytes.map (fun b => b.toNat)) := by
    simpa [parserKeyBytesCodePoints?] using parserKeyBytesCodePoints?_ascii bytes h
  have hnc : ∀ c ∈ bytes.map (fun b => b.toNat), IsNoncharacter c = false := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
    apply isNoncharacter_false_of_lt_80
    have hb' := h b hb
    omega
  exact (ModelFused.bodyNonchar_spec_holds (ByteString.literal bytes) 0
    bytes.length (bytes.map (fun b => b.toNat)) 0 hdec).1.mpr hnc

private theorem bodyNonchar_literal_none_of_toList
    {bs : Bytes} {lo to : Nat} {l : List UInt8}
    (hslice : ((bs.drop lo).take (to - lo)).toList = l) :
    ModelFused.bodyNonchar bs lo to = none →
    ModelFused.bodyNonchar (ByteString.literal l) 0 l.length = none := by
  intro h
  rw [ModelFused.bodyNonchar_eq_none_iff] at h ⊢
  have hlitSlice : ((ByteString.literal l).drop 0).take (l.length - 0) =
      ByteString.literal l := by
    rw [ByteString.drop_zero, Nat.sub_zero]
    apply ByteString.eq_of_toList_eq
    simp [ByteString.toList_take, ByteString.toList_literal]
  have hlitList :
      ((((ByteString.literal l).drop 0).take (l.length - 0)).toList.map
        UInt8.toNat) =
      (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) := by
    rw [hlitSlice, ByteString.toList_literal, ← hslice]
  rw [hlitList]
  exact h

private theorem decodeBody_parserBodyBytes_eq {s : ParserState}
    {bodyStart close : Nat}
    (hstart : bodyStart ≤ close) (hdoc : s.n = s.doc.size)
    (hclose : close ≤ s.n) :
    ModelFused.decodeBody
        (ByteString.literal (parserBodyBytes s bodyStart close))
        0 (close - bodyStart) =
      ModelFused.decodeBody s.doc bodyStart close := by
  let body := parserBodyBytes s bodyStart close
  let len := close - bodyStart
  have hbodyLen : body.length = len :=
    parserBodyBytes_length_local hdoc hstart hclose
  have hlitLen : len ≤ (ByteString.literal body).length := by
    rw [ByteString.length_eq_size, ByteString.size_literal]
    omega
  have hdocLen : close ≤ s.doc.length := by
    rw [ByteString.length_eq_size]
    omega
  have hslice : ((ByteString.literal body).drop 0).take (len - 0) =
      (s.doc.drop bodyStart).take (close - bodyStart) := by
    have hlit : ((ByteString.literal body).drop 0).take (len - 0) =
        ByteString.literal body := by
      rw [show len = body.length from hbodyLen.symm]
      rw [ByteString.drop_zero, Nat.sub_zero]
      apply ByteString.eq_of_toList_eq
      simp [ByteString.toList_take, ByteString.toList_literal]
    have hdocSlice : (s.doc.drop bodyStart).take (close - bodyStart) =
        ByteString.literal body := by
      apply ByteString.eq_of_toList_eq
      simp [body, parserBodyBytes, ByteString.toList_take,
        ByteString.toList_drop, ByteString.toList_literal]
    exact hlit.trans hdocSlice.symm
  have hiff : ∀ cs : List Nat,
      ModelFused.decodeBody s.doc bodyStart close = some cs ↔
        ModelFused.decodeBody (ByteString.literal body) 0 len = some cs := by
    intro cs
    rw [ModelFused.decodeBody_spec_fixed s.doc bodyStart close cs hdocLen,
      ModelFused.decodeBody_spec_fixed (ByteString.literal body) 0 len cs hlitLen]
    rw [hslice]
  cases hd : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      cases hl : ModelFused.decodeBody (ByteString.literal body) 0 len with
      | none => rfl
      | some cs =>
          have h2 := (hiff cs).mpr hl
          rw [hd] at h2
          cases h2
  | some cs =>
      cases hl : ModelFused.decodeBody (ByteString.literal body) 0 len with
      | none =>
          have h2 := (hiff cs).mp hd
          rw [hl] at h2
          cases h2
      | some cs' =>
          have h1 := (hiff cs).mp hd
          rw [hl] at h1
          injection h1 with h
          rw [h]

private theorem newAscii_ok_keyBytes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {body : List UInt8} {obj : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newAscii s body = .ok (s', obj)) :
    ∃ c ps, s'.snk.base.refs.inv.heap.lookup obj = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? body = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal body) 0 body.length =
        none := by
  have hok := heff.newAscii_ok hinv h
  unfold ParserNewAsciiStringOk at hok
  rcases hok with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound,
    hcell, hms, himg, hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  have hdec := parserKeyBytesCodePoints?_ascii body hbound
  have hbn := bodyNonchar_literal_none_of_ascii body hbound
  rcases hcell with ⟨c, hlook, hobj⟩
  exact ⟨c, st, hlook, hobj, by simpa [hcps] using hdec, hbn⟩

private theorem newUnicodeKnown_ok_keyBytes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {body : List UInt8} {nchars maxchar : Nat}
    {obj : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newUnicodeKnown s body nchars maxchar = .ok (s', obj)) :
    ∃ c ps, s'.snk.base.refs.inv.heap.lookup obj = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? body = some ps.codePoints := by
  have hok := heff.newUnicodeKnown_ok hinv h
  unfold ParserNewUnicodeKnownOk at hok
  rcases hok with ⟨r, out, st, cs, hsucc, hr, hdec, hlen, hmax,
    hmaxle, hbound, hkind, hcps, hcpslen, hcell, hms, himg,
    hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  rcases hcell with ⟨c, hlook, hobj⟩
  have hdec' : parserKeyBytesCodePoints? body = some cs := by
    simpa [parserKeyBytesCodePoints?] using hdec
  exact ⟨c, st, hlook, hobj, by simpa [hcps] using hdec'⟩

private theorem pushCached_keyHeap {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {obj : ObjId} {res : Except Fail Unit}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (h : effects.pushCached s obj = (s', res)) :
    KeyHeapFrame s s' := by
  have hs := heff.pushCached_spec hinv hlive h
  obtain ⟨_, _, _, _, _, _, _, _, hg, hl, _, _, hheap⟩ := hs
  exact ⟨⟨hg, hl⟩, hheap⟩

private theorem pushCached_inv {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {obj : ObjId} {res : Except Fail Unit}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (h : effects.pushCached s obj = (s', res)) :
    ParserInv S s' :=
  (heff.pushCached_spec hinv hlive h).1

private theorem pushBuilt_ok_refsInv {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {obj : ObjId}
    (hinv : ParserInv S s)
    (hpre : obj ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs obj + 1 ≤
        s.snk.base.refs.inv.owned.occurs obj ∧
      obj ∉ s.keyCache.ids)
    (h : effects.pushBuilt s (.ok obj) = (s', .ok ())) :
    s'.snk.base.refs.inv = s.snk.base.refs.inv := by
  have hpre' : ∀ o', (Except.ok obj : Except Fail ObjId) = .ok o' ->
      o' ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o' + 1 ≤
        s.snk.base.refs.inv.owned.occurs o' ∧
      o' ∉ s.keyCache.ids := by
    intro o' ho'
    injection ho' with hEq
    subst hEq
    exact hpre
  have hs := heff.pushBuilt_spec hinv hpre' h
  obtain ⟨_, _, _, _, _, _, _, _, _, hOk, _, _, _, _, _, _⟩ := hs
  rcases (hOk obj rfl rfl) with
    ⟨_hpend, _hfr, _herrO, _hslack, _hkc, hinvEq, _hslot, _hstack, _hroot⟩
  exact hinvEq

private theorem parserRememberKeyInv_heapObj {A : AllocOp} {s : ParserState}
    {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (x : ObjId) (c : HeapObject)
    (hx : s.snk.base.refs.inv.heap.lookup x = some c) :
    ∃ c' : HeapObject,
      (parserRememberKeyInv A s bytes len obj).snk.base.refs.inv.heap.lookup x =
        some c' ∧ c'.obj = c.obj := by
  unfold parserRememberKeyInv
  dsimp only
  exact FusedRememberKeyDenotes_heapObj_local x c hx

private theorem keyCacheStoreTableUpdate_newSlot_take
    (bytes : List UInt8) (len : Nat) (oldBytes : List UInt8)
    (hlen : len ≤ bytes.length) :
    ((bytes.take len ++ oldBytes.drop len).take len) = bytes.take len := by
  have htakeLen : (bytes.take len).length = len := by
    rw [List.length_take]
    omega
  calc
    (bytes.take len ++ oldBytes.drop len).take len
        = (bytes.take len ++ oldBytes.drop len).take
            (bytes.take len).length := by
          rw [htakeLen]
    _ = bytes.take len := by
          rw [List.take_append_of_le_length
              (Nat.le_refl (bytes.take len).length), List.take_length]

private theorem sourceStringEffects_cacheStore_keyCacheContent
    {S : Singletons} {A : AllocOp} {E : Env}
    (heff : (sourceStringEffects S A E).Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hlen : len ≤ bytes.length)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (herrObj : obj ∉ s.snk.base.refs.inv.errRefs)
    (hdec : ∃ c ps, s.snk.base.refs.inv.heap.lookup obj = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len =
        none) :
    ParserKeyCacheContent
      ((sourceStringEffects S A E).cacheStore s bytes len obj) := by
  let out := keyCacheStore s.keyCache s.snk.base.refs.inv bytes len obj
  let s' : ParserState :=
    { s with
      keyCache := out.1,
      snk := { s.snk with
        base := { s.snk.base with
          refs := { s.snk.base.refs with inv := out.2 } } } }
  have hs'Eq :
      (sourceStringEffects S A E).cacheStore s bytes len obj = s' := rfl
  rw [hs'Eq]
  have hev : HeapEvictPres s s' bytes len := by
    have hf := cacheStore_facts (effects := sourceStringEffects S A E) heff
      (s := s) (bytes := bytes) (len := len) (obj := obj)
      hinv hlen hlive herrObj
    simpa only [hs'Eq] using hf.2.2.2.2
  have hpost := keyCacheStore_contract (S := S) (kc := s.keyCache)
    (inv := s.snk.base.refs.inv) (bytes := bytes) (len := len) (obj := obj)
    hinv.keyCacheValid hlen (fun _ _ => hlive) (fun _ _ => herrObj)
  unfold KeyCacheStorePost at hpost
  dsimp only at hpost
  rcases hpost with ⟨hvalid, _, _, _, _, _, _, hgatePost, hsuccPost⟩
  unfold ParserKeyCacheContent at hcontent
  rcases hcontent with ⟨hsingle, htable, hlocal⟩
  have hcontentRaw : ParserKeyCacheContent s := ⟨hsingle, htable, hlocal⟩
  have hlocalF : FusedKeyCacheLocalContent s.snk.base := by
    unfold FusedKeyCacheLocalContent
    cases hk : s.snk.base.keyCache with
    | none => simp [hk]
    | some kc =>
        simp only [hk] at hlocal ⊢
        exact hlocal
  have hkeyLoc : s'.snk.base.keyCache = s.snk.base.keyCache := rfl
  have hlocalNew : FusedKeyCacheLocalContent s'.snk.base :=
    cacheStore_local_content_preserved (S := S) hinv hlocalF hev hkeyLoc
  have hvalidOutS' : KeyCacheValid S s'.keyCache s'.snk.base.refs.inv := by
    simpa [s'] using hvalid
  have hsingleTarget : ∀ (i : Nat) (o : ObjId),
      s'.keyCache.single.getD i none = some o ->
      ∃ (c : HeapObject) (ps : PyStr),
        s'.snk.base.refs.inv.heap.lookup o = some c ∧
        c.obj = .str ps ∧ ps.codePoints = [i] ∧
        ModelFused.bodyNonchar (ByteString.literal [UInt8.ofNat i]) 0 1 =
          none := by
    intro i o hget
    by_cases hg : s.keyCache.enabled = false ∨ keyCacheMaxLen < len
    · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hgatePost hg
      have hget' : s.keyCache.single.getD i none = some o := by
        simpa [s', out, hout] using hget
      rcases hsingle i o hget' with ⟨c, ps, hlook, hobj, hpts, hbn⟩
      have hinv' : s'.snk.base.refs.inv = s.snk.base.refs.inv := by
        simpa [s', out, hout]
      exact ⟨c, ps, by simpa [hinv'] using hlook, hobj, hpts, hbn⟩
    · have henT : s.keyCache.enabled = true := by
        cases h : s.keyCache.enabled with
        | false => exact absurd (Or.inl h) hg
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun hh => hg (Or.inr hh)
        omega
      rcases hsuccPost henT hlenMax with
        ⟨-, -, hdedup, hother⟩
      by_cases hold : keyCacheStoreOld s.keyCache bytes len = some obj
      · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hdedup hold
        have hget' : s.keyCache.single.getD i none = some o := by
          simpa [s', out, hout] using hget
        rcases hsingle i o hget' with ⟨c, ps, hlook, hobj, hpts, hbn⟩
        have hinv' : s'.snk.base.refs.inv = s.snk.base.refs.inv := by
          simpa [s', out, hout]
        exact ⟨c, ps, by simpa [hinv'] using hlook, hobj, hpts, hbn⟩
      · rcases hother hold with ⟨_, _, hcacheEq⟩
        let old := keyCacheStoreOld s.keyCache bytes len
        by_cases hsingleCase : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
            bytes = b :: rest ∧ b.toNat < 128
        · rcases hsingleCase with ⟨hlen1, b, rest, hbytesEq, hb⟩
          subst len
          subst bytes
          have hout1 : s'.keyCache =
              keyCacheSetSingle s.keyCache b.toNat obj := by
            have hout1' : out.1 = keyCacheSetSingle s.keyCache b.toNat obj := by
              simpa [out, old, hb] using hcacheEq
            simpa [s'] using hout1'
          have hgetOut : (keyCacheSetSingle s.keyCache b.toNat obj).single.getD
              i none = some o := by
            simpa only [hout1] using hget
          by_cases hi : i = b.toNat
          · subst i
            have hbLen : b.toNat < s.keyCache.single.length := by
              rw [hinv.keyCacheValid.single_len]
              simpa [keyCacheSingleLen] using hb
            have hgetObj :
                (keyCacheSetSingle s.keyCache b.toNat obj).single.getD
                  b.toNat none = some obj := by
              unfold keyCacheSetSingle
              dsimp only
              exact keyCacheSetAt_getD_self s.keyCache.single b.toNat
                (some obj) none hbLen
            rw [hgetObj] at hgetOut
            have hoEq : obj = o := by simpa using hgetOut
            have hbOutLen : b.toNat < s'.keyCache.single.length := by
              have hslen := hvalidOutS'.single_len
              rw [hslen]
              simpa [keyCacheSingleLen] using hb
            have hgetSelf : s'.keyCache.single.getD b.toNat none = some obj := by
              simpa [hout1, hgetObj]
            have hmemObj : obj ∈ s'.keyCache.ids :=
              single_getD_some_mem_ids_local hbOutLen hgetSelf
            rcases hdec with ⟨c, ps, hlook, hobj, hpts, hbn⟩
            have hpts' : parserKeyBytesCodePoints? [b] = some ps.codePoints := by
              simpa using hpts
            have hsingleDec := cs_parserKeyBytesCodePoints_single hb
            rw [hsingleDec] at hpts'
            injection hpts' with hpsEq
            have hpsPoints : ps.codePoints = [b.toNat] := hpsEq.symm
            have hbnSingle : ModelFused.bodyNonchar
                (ByteString.literal [UInt8.ofNat b.toNat]) 0 1 = none := by
              simpa [List.take, UInt8.ofNat_toNat] using hbn
            rcases heapEvict_lookup_of_global_live
                (S := S) (s := s) (t := s') (bytes := b :: rest)
                (len := 1) hev hvalidOutS' hlook hmemObj with
              ⟨c', hlook', hobj'⟩
            rw [<- hoEq]
            exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpsPoints,
              hbnSingle⟩
          · have hgetOld : s.keyCache.single.getD i none = some o :=
              keyCacheSetSingle_getD_other_local hi hgetOut
            rcases hsingle i o hgetOld with ⟨c, ps, hlook, hobj, hpts, hbn⟩
            have hmemOut : o ∈ s'.keyCache.ids := by
              have hlenOut : i < s'.keyCache.single.length :=
                getD_some_lt_length_local (l := s'.keyCache.single) hget
              exact single_getD_some_mem_ids_local hlenOut hget
            rcases heapEvict_lookup_of_global_live
                (S := S) (s := s) (t := s') (bytes := b :: rest)
                (len := 1) hev hvalidOutS' hlook hmemOut with
              ⟨c', hlook', hobj'⟩
            exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hbn⟩
        · have hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
              bytes = b :: rest ∧ b.toNat < 128) := hsingleCase
          have htableEq : s'.keyCache =
              keyCacheStoreTableUpdate s.keyCache bytes len obj := by
            have htableEq' : out.1 =
                keyCacheStoreTableUpdate s.keyCache bytes len obj := by
              cases len with
              | zero => simpa [out, old] using hcacheEq
              | succ n =>
                  cases n with
                  | zero =>
                      cases bytes with
                      | nil => simpa [out, old] using hcacheEq
                      | cons b rest =>
                          have hbNot : ¬ b.toNat < 128 := by
                            intro hb
                            exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
                          simpa [out, old, Bool.false_eq_true, hbNot] using hcacheEq
                  | succ m => simpa [out, old] using hcacheEq
            simpa [s'] using htableEq'
          have hgetOld : s.keyCache.single.getD i none = some o := by
            simpa only [htableEq, keyCacheStoreTableUpdate,
              keyCacheSetTableSlot] using hget
          rcases hsingle i o hgetOld with ⟨c, ps, hlook, hobj, hpts, hbn⟩
          have hmemOut : o ∈ s'.keyCache.ids := by
            have hlenOut : i < s'.keyCache.single.length :=
              getD_some_lt_length_local (l := s'.keyCache.single) hget
            exact single_getD_some_mem_ids_local hlenOut hget
          rcases heapEvict_lookup_of_global_live
              (S := S) (s := s) (t := s') (bytes := bytes)
              (len := len) hev hvalidOutS' hlook hmemOut with
            ⟨c', hlook', hobj'⟩
          exact ⟨c', ps, hlook', by rw [hobj']; exact hobj, hpts, hbn⟩
  have htableTarget : ∀ (slot : KeyCacheSlot), slot ∈ s'.keyCache.table ->
      ∀ (o : ObjId), slot.obj = some o ->
      ∃ (c : HeapObject) (ps : PyStr),
        s'.snk.base.refs.inv.heap.lookup o = some c ∧
        c.obj = .str ps ∧
        parserKeyBytesCodePoints? (slot.bytes.take slot.len) = some ps.codePoints ∧
        ModelFused.bodyNonchar
          (ByteString.literal (slot.bytes.take slot.len)) 0 slot.len =
          none := by
    intro slot hmem o hobj
    by_cases hg : s.keyCache.enabled = false ∨ keyCacheMaxLen < len
    · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hgatePost hg
      have hmem' : slot ∈ s.keyCache.table := by
        simpa [s', out, hout] using hmem
      have hobj' : slot.obj = some o := hobj
      rcases htable slot hmem' o hobj' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
      have hinv' : s'.snk.base.refs.inv = s.snk.base.refs.inv := by
        simpa [s', out, hout]
      exact ⟨c, ps, by simpa [hinv'] using hlook, hobjc, hpts, hbn⟩
    · have henT : s.keyCache.enabled = true := by
        cases h : s.keyCache.enabled with
        | false => exact absurd (Or.inl h) hg
        | true => rfl
      have hlenMax : len ≤ keyCacheMaxLen := by
        have hnot : ¬ keyCacheMaxLen < len := fun hh => hg (Or.inr hh)
        omega
      rcases hsuccPost henT hlenMax with ⟨-, -, hdedup, hother⟩
      by_cases hold : keyCacheStoreOld s.keyCache bytes len = some obj
      · have hout : out = (s.keyCache, s.snk.base.refs.inv) := hdedup hold
        have hmem' : slot ∈ s.keyCache.table := by
          simpa [s', out, hout] using hmem
        have hobj' : slot.obj = some o := hobj
        rcases htable slot hmem' o hobj' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
        have hinv' : s'.snk.base.refs.inv = s.snk.base.refs.inv := by
          simpa [s', out, hout]
        exact ⟨c, ps, by simpa [hinv'] using hlook, hobjc, hpts, hbn⟩
      · rcases hother hold with ⟨_, _, hcacheEq⟩
        let old := keyCacheStoreOld s.keyCache bytes len
        by_cases hsingleCase : len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
            bytes = b :: rest ∧ b.toNat < 128
        · rcases hsingleCase with ⟨hlen1, b, rest, hbytesEq, hb⟩
          subst len
          subst bytes
          have hout1 : s'.keyCache =
              keyCacheSetSingle s.keyCache b.toNat obj := by
            have hout1' : out.1 = keyCacheSetSingle s.keyCache b.toNat obj := by
              simpa [out, old, hb] using hcacheEq
            simpa [s'] using hout1'
          have hmemOld : slot ∈ s.keyCache.table := by
            simpa only [hout1, keyCacheSetSingle] using hmem
          have hobj' : slot.obj = some o := hobj
          rcases htable slot hmemOld o hobj' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
          have hmemOut : o ∈ s'.keyCache.ids := by
            have hmemOut' : slot ∈ s'.keyCache.table := by
              simpa only [hout1, keyCacheSetSingle] using hmemOld
            exact table_slot_obj_mem_ids_local hmemOut' hobj
          rcases heapEvict_lookup_of_global_live
              (S := S) (s := s) (t := s') (bytes := b :: rest)
              (len := 1) hev hvalidOutS' hlook hmemOut with
            ⟨c', hlook', hobj'⟩
          exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hbn⟩
        · have hnotSingle : ¬ (len = 1 ∧ ∃ (b : UInt8) (rest : List UInt8),
              bytes = b :: rest ∧ b.toNat < 128) := hsingleCase
          have htableEq : s'.keyCache =
              keyCacheStoreTableUpdate s.keyCache bytes len obj := by
            have htableEq' : out.1 =
                keyCacheStoreTableUpdate s.keyCache bytes len obj := by
              cases len with
              | zero => simpa [out, old] using hcacheEq
              | succ n =>
                  cases n with
                  | zero =>
                      cases bytes with
                      | nil => simpa [out, old] using hcacheEq
                      | cons b rest =>
                          have hbNot : ¬ b.toNat < 128 := by
                            intro hb
                            exact hnotSingle ⟨rfl, b, rest, rfl, hb⟩
                          simpa [out, old, Bool.false_eq_true, hbNot] using hcacheEq
                  | succ m => simpa [out, old] using hcacheEq
            simpa [s'] using htableEq'
          have hmemOut' : slot ∈
              (keyCacheStoreTableUpdate s.keyCache bytes len obj).table := by
            simpa only [htableEq] using hmem
          rcases keyCacheTableUpdate_mem_local hmemOut' with hmemOld | hEqSlot
          · have hobj' : slot.obj = some o := hobj
            rcases htable slot hmemOld o hobj' with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
            have hmemOut : o ∈ s'.keyCache.ids := by
              have hmemOutT : slot ∈ s'.keyCache.table := by
                simpa only [htableEq] using hmemOut'
              exact table_slot_obj_mem_ids_local hmemOutT hobj
            rcases heapEvict_lookup_of_global_live
                (S := S) (s := s) (t := s') (bytes := bytes)
                (len := len) hev hvalidOutS' hlook hmemOut with
              ⟨c', hlook', hobj'⟩
            exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc, hpts, hbn⟩
          · have hobjSlot := hobj
            rw [hEqSlot] at hobjSlot
            have hoEq : obj = o := by
              have hsome : some obj = some o := by
                simpa [KeyCacheSlot.objId] using hobjSlot
              injection hsome with hEq
            rcases hdec with ⟨c, ps, hlook, hobjc, hpts, hbn⟩
            have hmemOut : obj ∈ s'.keyCache.ids := by
              have hmemOutT : slot ∈ s'.keyCache.table := by
                simpa only [htableEq] using hmemOut'
              have hobjSlot' : slot.obj = some obj := by
                rw [hEqSlot]
              exact table_slot_obj_mem_ids_local hmemOutT hobjSlot'
            rcases heapEvict_lookup_of_global_live
                (S := S) (s := s) (t := s') (bytes := bytes)
                (len := len) hev hvalidOutS' hlook hmemOut with
              ⟨c', hlook', hobj'⟩
            have htakeSlot : slot.bytes.take slot.len = bytes.take len := by
              rw [hEqSlot]
              dsimp only
              exact keyCacheStoreTableUpdate_newSlot_take bytes len
                (keyCacheTableSlot s.keyCache
                  (keyCacheSlotOfHash (keyCacheHash bytes len))).bytes hlen
            have hslotLen : slot.len = len := by rw [hEqSlot]
            rw [<- hoEq]
            refine ⟨c', ps, hlook', by rw [hobj']; exact hobjc, ?_, ?_⟩
            · simpa [htakeSlot] using hpts
            · rw [htakeSlot, hslotLen]
              exact hbn
  refine ⟨?_, ?_, ?_⟩
  · intro i o hget
    exact hsingleTarget i o hget
  · intro slot hmem o hobj
    exact htableTarget slot hmem o hobj
  ·
    unfold FusedKeyCacheLocalContent at hlocalNew
    cases hk : s'.snk.base.keyCache with
    | none =>
        simp only [hk] at hlocalNew ⊢
    | some kc =>
        simp only [hk] at hlocalNew ⊢
        exact hlocalNew

private def ScanKeyContentOutcome : ScanOutcome ParserState -> Prop
  | .ok t => ParserKeyCacheContent t
  | .error t _ => ParserKeyCacheContent t
  | .outOfFuel _ => False

private theorem parserFailOutcome_keyContent (s : ParserState)
    (hcontent : ParserKeyCacheContent s) (reason offset : Nat) :
    ScanKeyContentOutcome (parserFailOutcome s reason offset) := by
  unfold ScanKeyContentOutcome parserFailOutcome parserFailSource
  dsimp only
  exact ParserKeyCacheContent.preserve_of_frames hcontent
    (HeapObjPres.of_inv_eq rfl) rfl rfl

private theorem parseEscapedStagedSource_content {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q bodyStart close : Nat)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hclose : close ≤ s.n) :
    ScanKeyContentOutcome
      (parseEscapedStagedSource effects s q bodyStart close) := by
  have hkh := parseEscapedStagedSource_keyHeap (effects := effects) heff
    s q bodyStart close hinv hclose
  have hst := parseEscapedStagedSource_stack (effects := effects) heff
    s q bodyStart close hinv hclose
  cases hr : parseEscapedStagedSource effects s q bodyStart close with
  | ok t =>
      have hk : KeyHeapFrame s t := by
        have h := hkh
        rw [hr] at h
        simpa [ScanKeyHeapOutcome] using h
      exact ParserKeyCacheContent.of_keyCacheFrame hcontent hk.2 hk.1
  | error t e =>
      have hk : KeyHeapFrame s t := by
        have h := hkh
        rw [hr] at h
        simpa [ScanKeyHeapOutcome] using h
      exact ParserKeyCacheContent.of_keyCacheFrame hcontent hk.2 hk.1
  | outOfFuel t =>
      have hs := hst
      rw [hr] at hs
      exact hs

private theorem parseStringHighSource_keyContent {S : Singletons}
    {A : AllocOp} {E : Env}
    (hA : A.Admissible) (heff : (sourceStringEffects S A E).Spec S)
    (s : ParserState) (bodyStart close : Nat) (cacheKeys : Bool)
    (hcacheKeys : cacheKeys = true)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hstart : bodyStart ≤ close) (hclose : close ≤ s.n) :
    ScanKeyContentOutcome
      (parseStringHighSource (sourceStringEffects S A E) s
        bodyStart close cacheKeys) := by
  unfold parseStringHighSource
  dsimp only
  let s1 : ParserState := { s with sawHigh := true }
  have hinv1 : ParserInv S s1 := parserInv_set_sawHigh hinv
  have hcontent1 : ParserKeyCacheContent s1 :=
    ParserKeyCacheContent.preserve_of_frames hcontent
      (HeapObjPres.of_inv_eq rfl) rfl rfl
  have hbodyLen : (parserBodyBytes s1 bodyStart close).length =
      close - bodyStart := by
    have h := parserBodyBytes_length_local (s := s) (bodyStart := bodyStart)
      (close := close) hinv.docShape hstart hclose
    simpa [s1, parserBodyBytes] using h
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      exact parserFailOutcome_keyContent s1 hcontent1
        sinkReasonBadUtf8 s.n
  | some cs =>
      dsimp only
      cases hnon : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          exact parserFailOutcome_keyContent s1 hcontent1
            sinkReasonNoncharacter k
      | none =>
          dsimp only
          let body := parserBodyBytes s1 bodyStart close
          let len := close - bodyStart
          have hlitNon : ModelFused.bodyNonchar
              (ByteString.literal (parserBodyBytes s1 bodyStart close))
              0 (parserBodyBytes s1 bodyStart close).length = none :=
            bodyNonchar_literal_none_of_toList
              (bs := s1.doc) (lo := bodyStart) (to := close)
              (l := parserBodyBytes s1 bodyStart close) rfl
              (by simpa [s1] using hnon)
          cases hnew : (sourceStringEffects S A E).newUnicodeKnown s1
              body cs.length (parserMaxCodePoint cs) with
          | error f =>
              dsimp only
              cases hpb : (sourceStringEffects S A E).pushBuilt s1 (.error f) with
              | mk s2 r2 =>
                  cases r2 with
                  | error f2 =>
                      dsimp only
                      have hk := pushBuilt_errorBuilt_keyHeap (S := S)
                        (effects := sourceStringEffects S A E) heff
                        (s := s1) (s' := s2) (f := f) (r := .error f2)
                        hinv1 hpb
                      have hc2 :=
                        ParserKeyCacheContent.of_keyCacheFrame hcontent1 hk.2 hk.1
                      simpa [ScanKeyContentOutcome] using hc2
                  | ok u =>
                      cases u
                      dsimp only
                      have hk := pushBuilt_errorBuilt_keyHeap (S := S)
                        (effects := sourceStringEffects S A E) heff
                        (s := s1) (s' := s2) (f := f) (r := .ok ())
                        hinv1 hpb
                      have hc2 :=
                        ParserKeyCacheContent.of_keyCacheFrame hcontent1 hk.2 hk.1
                      simpa [ScanKeyContentOutcome] using hc2
          | ok pair =>
              obtain ⟨s2, obj⟩ := pair
              dsimp only
              obtain ⟨hinv2, hsr2, hpre2, hfresh2⟩ :=
                newUnicodeKnown_ok_facts
                  (effects := sourceStringEffects S A E) heff
                  (s := s1) (s' := s2) hinv1 hnew
              have hkh2 := newUnicodeKnown_ok_keyHeap
                (effects := sourceStringEffects S A E) heff
                (s := s1) (s' := s2) hinv1 hnew
              have hcontent2 :=
                ParserKeyCacheContent.of_keyCacheFrame hcontent1 hkh2.2 hkh2.1
              have hdec2 := newUnicodeKnown_ok_keyBytes
                (effects := sourceStringEffects S A E) heff
                (s := s1) (s' := s2) hinv1 hnew
              cases hpb : (sourceStringEffects S A E).pushBuilt s2 (.ok obj) with
              | mk s3 r3 =>
                  cases r3 with
                  | error f2 =>
                      dsimp only
                      have hkh3 := constructor_pushBuilt_ok_keyHeap (S := S)
                        (effects := sourceStringEffects S A E) heff
                        (s := s1) (s1 := s2) (s2 := s3)
                        (obj := obj) (r := .error f2)
                        hsr2 hkh2 hinv2 hpre2 hfresh2 hpb
                      have hc3 :=
                        ParserKeyCacheContent.of_keyCacheFrame hcontent1
                          hkh3.2 hkh3.1
                      simpa [ScanKeyContentOutcome] using hc3
                  | ok u =>
                      cases u
                      dsimp only
                      have hkh3 := constructor_pushBuilt_ok_keyHeap (S := S)
                        (effects := sourceStringEffects S A E) heff
                        (s := s1) (s1 := s2) (s2 := s3)
                        (obj := obj) (r := .ok ())
                        hsr2 hkh2 hinv2 hpre2 hfresh2 hpb
                      have hc3 :=
                        ParserKeyCacheContent.of_keyCacheFrame hcontent1
                          hkh3.2 hkh3.1
                      have hinv3 : ParserInv S s3 := by
                        have hsh := pushBuilt_ok_shape (S := S)
                          (effects := sourceStringEffects S A E) heff
                          (s := s2) (s' := s3) (o := obj) (r := .ok ())
                          hinv2 hpre2 hpb
                        exact hsh.1
                      rw [if_pos hcacheKeys]
                      by_cases hgate :
                          (decide (close - bodyStart ≤ keyCacheMaxKey) &&
                            parserCacheUsable s3) = true
                      · rw [if_pos hgate]
                        rcases hdec2 with ⟨c, ps, hlook2, hobjc, hpts2⟩
                        have hinvEq3 := pushBuilt_ok_refsInv
                          (effects := sourceStringEffects S A E)
                          heff hinv2 hpre2 hpb
                        have hlook3 : s3.snk.base.refs.inv.heap.lookup obj =
                            some c := by
                          rw [hinvEq3]
                          exact hlook2
                        have htakeBody :
                            (parserBodyBytes s1 bodyStart close).take
                              (close - bodyStart) =
                            parserBodyBytes s1 bodyStart close := by
                          rw [<- hbodyLen]
                          exact List.take_length
                        have hpts3 : parserKeyBytesCodePoints?
                            ((parserBodyBytes s1 bodyStart close).take
                              (close - bodyStart)) = some ps.codePoints := by
                          rw [htakeBody]
                          simpa [body] using hpts2
                        have hbn3 : ModelFused.bodyNonchar
                            (ByteString.literal
                              ((parserBodyBytes s1 bodyStart close).take
                                (close - bodyStart))) 0 (close - bodyStart) =
                              none := by
                          rw [htakeBody, ← hbodyLen]
                          exact hlitNon
                        have hcontentR :=
                          parserRememberKeyInv_keyCacheContent (S := S) (A := A)
                            hA hinv3 hc3
                            ⟨c, ps, hlook3, hobjc, hpts3, hbn3⟩
                        change ParserKeyCacheContent
                          (parserRememberKeyInv A s3
                            (parserBodyBytes s1 bodyStart close)
                            (close - bodyStart) obj)
                        exact hcontentR
                      · rw [if_neg hgate]
                        simpa [ScanKeyContentOutcome] using hc3

private theorem parseStringPlainConstruct_keyContent {S : Singletons}
    {A : AllocOp} {E : Env}
    (hA : A.Admissible) (heff : (sourceStringEffects S A E).Spec S)
    (s : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (hcacheKeys : cacheKeys = true)
    (hlenEq : len = body.length)
    (hstart : bodyStart ≤ close) (hclose : close ≤ s.n) :
    ScanKeyContentOutcome
      (parseStringPlainConstruct (sourceStringEffects S A E) s
        cacheable cacheKeys high close bodyStart len body) := by
  unfold parseStringPlainConstruct
  by_cases hh : high = true
  · rw [if_pos hh]
    have hsrc := parseStringHighSource_keyContent (S := S) (A := A) (E := E)
      hA heff s bodyStart close cacheKeys hcacheKeys hinv hcontent hstart hclose
    cases hres : parseStringHighSource (sourceStringEffects S A E) s
        bodyStart close cacheKeys with
    | ok t =>
        simp only [hres] at hsrc ⊢
        simp only [ScanKeyContentOutcome] at hsrc ⊢
        change ParserKeyCacheContent t
        exact hsrc
    | error t e =>
        simp only [hres] at hsrc ⊢
        simp only [ScanKeyContentOutcome] at hsrc ⊢
        exact hsrc
    | outOfFuel t =>
        simp only [hres] at hsrc ⊢
        simp only [ScanKeyContentOutcome] at hsrc ⊢
  · rw [if_neg hh]
    cases hnew : (sourceStringEffects S A E).newAscii s body with
    | error f =>
        dsimp only
        cases hpb : (sourceStringEffects S A E).pushBuilt s (.error f) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                have hk := pushBuilt_errorBuilt_keyHeap (S := S)
                  (effects := sourceStringEffects S A E) heff
                  (s := s) (s' := s2) (f := f) (r := .error f2) hinv hpb
                have hc2 :=
                  ParserKeyCacheContent.of_keyCacheFrame hcontent hk.2 hk.1
                simpa [ScanKeyContentOutcome] using hc2
            | ok u =>
                cases u
                dsimp only
                have hk := pushBuilt_errorBuilt_keyHeap (S := S)
                  (effects := sourceStringEffects S A E) heff
                  (s := s) (s' := s2) (f := f) (r := .ok ()) hinv hpb
                have hc2 :=
                  ParserKeyCacheContent.of_keyCacheFrame hcontent hk.2 hk.1
                simp only [ScanKeyContentOutcome]
                exact ParserKeyCacheContent.preserve_of_frames hc2
                  (HeapObjPres.of_inv_eq rfl) rfl rfl
    | ok pair =>
        obtain ⟨s1, obj⟩ := pair
        dsimp only
        obtain ⟨hinv1, hsr1, hpre1, hfresh1⟩ :=
          newAscii_ok_facts (effects := sourceStringEffects S A E) heff
            (s := s) (s' := s1) hinv hnew
        have hkh1 := newAscii_ok_keyHeap (effects := sourceStringEffects S A E)
          heff (s := s) (s' := s1) hinv hnew
        have hcontent1 :=
          ParserKeyCacheContent.of_keyCacheFrame hcontent hkh1.2 hkh1.1
        have hdecBody := newAscii_ok_keyBytes
          (effects := sourceStringEffects S A E) heff
          (s := s) (s' := s1) hinv hnew
        cases hpb : (sourceStringEffects S A E).pushBuilt s1 (.ok obj) with
        | mk s2 r2 =>
            cases r2 with
            | error f2 =>
                dsimp only
                have hkh2 := constructor_pushBuilt_ok_keyHeap (S := S)
                  (effects := sourceStringEffects S A E) heff
                  (s := s) (s1 := s1) (s2 := s2) (obj := obj)
                  (r := .error f2) hsr1 hkh1 hinv1 hpre1 hfresh1 hpb
                have hc2 :=
                  ParserKeyCacheContent.of_keyCacheFrame hcontent hkh2.2 hkh2.1
                simpa [ScanKeyContentOutcome] using hc2
            | ok u =>
                cases u
                dsimp only
                have hkh2 := constructor_pushBuilt_ok_keyHeap (S := S)
                  (effects := sourceStringEffects S A E) heff
                  (s := s) (s1 := s1) (s2 := s2) (obj := obj)
                  (r := .ok ()) hsr1 hkh1 hinv1 hpre1 hfresh1 hpb
                have hcontent2 :=
                  ParserKeyCacheContent.of_keyCacheFrame hcontent hkh2.2 hkh2.1
                have hsh := pushBuilt_ok_shape (S := S)
                  (effects := sourceStringEffects S A E) heff
                  (s := s1) (s' := s2) (o := obj) (r := .ok ())
                  hinv1 hpre1 hpb
                rcases hsh with ⟨hinv2, hstk2, hrt2, hfrm2, hroot2,
                  herr2, hheap2, hown2⟩
                have hinvEq2 := pushBuilt_ok_refsInv
                  (effects := sourceStringEffects S A E) heff
                  hinv1 hpre1 hpb
                rcases hdecBody with ⟨c, ps, hlook1, hobjc, hptsBody, hbnBody⟩
                have hlook2 : s2.snk.base.refs.inv.heap.lookup obj = some c := by
                  rw [hinvEq2]
                  exact hlook1
                have htakeBody : body.take len = body := by
                  rw [hlenEq]
                  exact List.take_length
                have hpts2 : parserKeyBytesCodePoints? (body.take len) =
                    some ps.codePoints := by
                  rw [htakeBody]
                  exact hptsBody
                have hbn2 : ModelFused.bodyNonchar
                    (ByteString.literal (body.take len)) 0 len = none := by
                  rw [htakeBody, hlenEq]
                  exact hbnBody
                have hdec2 : ∃ (c : HeapObject) (ps : PyStr),
                    s2.snk.base.refs.inv.heap.lookup obj = some c ∧
                    c.obj = .str ps ∧
                    parserKeyBytesCodePoints? (body.take len) =
                      some ps.codePoints ∧
                    ModelFused.bodyNonchar
                      (ByteString.literal (body.take len)) 0 len = none :=
                  ⟨c, ps, hlook2, hobjc, hpts2, hbn2⟩
                have hlive2 : s2.snk.base.refs.inv.heap.live obj = true := by
                  simp [Heap.live, hlook2]
                have hlenBody : len ≤ body.length := by omega
                rw [if_pos hcacheKeys]
                by_cases hcacheable : cacheable = true
                · rw [if_pos hcacheable]
                  have hcontentR : ParserKeyCacheContent
                      (parserRememberKeyInv A s2 body len obj) :=
                    parserRememberKeyInv_keyCacheContent (S := S) (A := A)
                      hA hinv2 hcontent2 hdec2
                  have hinvR : ParserInv S
                      (parserRememberKeyInv A s2 body len obj) :=
                    parserRememberKeyInv_preserves_ParserInv hA hinv2
                      body len obj hlive2
                  have hRfacts := rememberKey_facts
                    (effects := sourceStringEffects S A E)
                    (bytes := body) (len := len) (obj := obj)
                    heff hinv2 hlive2
                  rcases hRfacts with ⟨_, _, herrEqR, _⟩
                  have herrR : obj ∉
                      (parserRememberKeyInv A s2 body len obj).snk.base.refs.inv.errRefs := by
                    have hEq : (parserRememberKeyInv A s2 body len obj).snk.base.refs.inv.errRefs =
                        s2.snk.base.refs.inv.errRefs := by
                      simpa [sourceStringEffects] using herrEqR
                    rw [hEq]
                    exact herr2
                  rcases parserRememberKeyInv_heapObj (A := A) (s := s2)
                      (bytes := body) (len := len) (obj := obj)
                      obj c hlook2 with ⟨cR, hlookR, hobjR⟩
                  have hliveR : (parserRememberKeyInv A s2 body len obj).snk.base.refs.inv.heap.live
                      obj = true := by
                    simp [Heap.live, hlookR]
                  have hdecR : ∃ (c : HeapObject) (ps : PyStr),
                      (parserRememberKeyInv A s2 body len obj).snk.base.refs.inv.heap.lookup
                        obj = some c ∧
                      c.obj = .str ps ∧
                      parserKeyBytesCodePoints? (body.take len) =
                        some ps.codePoints ∧
                      ModelFused.bodyNonchar
                        (ByteString.literal (body.take len)) 0 len = none :=
                    ⟨cR, ps, hlookR, by rw [hobjR]; exact hobjc, hpts2, hbn2⟩
                  by_cases hlenMax : len ≤ keyCacheMaxLen
                  · rw [if_pos hlenMax]
                    have hcontentC := sourceStringEffects_cacheStore_keyCacheContent
                      (S := S) (A := A) (E := E) heff
                      (s := parserRememberKeyInv A s2 body len obj)
                      hinvR hcontentR hlenBody hliveR herrR hdecR
                    simp only [ScanKeyContentOutcome]
                    exact ParserKeyCacheContent.preserve_of_frames hcontentC
                      (HeapObjPres.of_inv_eq rfl) rfl rfl
                  · rw [if_neg hlenMax]
                    simp only [ScanKeyContentOutcome]
                    exact ParserKeyCacheContent.preserve_of_frames hcontentR
                      (HeapObjPres.of_inv_eq rfl) rfl rfl
                · rw [if_neg hcacheable]
                  by_cases hlenMax : len ≤ keyCacheMaxLen
                  · rw [if_pos hlenMax]
                    have hcontentC := sourceStringEffects_cacheStore_keyCacheContent
                      (S := S) (A := A) (E := E) heff
                      (s := s2) hinv2 hcontent2 hlenBody hlive2 herr2 hdec2
                    simp only [ScanKeyContentOutcome]
                    exact ParserKeyCacheContent.preserve_of_frames hcontentC
                      (HeapObjPres.of_inv_eq rfl) rfl rfl
                  · rw [if_neg hlenMax]
                    simp only [ScanKeyContentOutcome]
                    exact ParserKeyCacheContent.preserve_of_frames hcontent2
                      (HeapObjPres.of_inv_eq rfl) rfl rfl

private theorem parseStringPlainAfterFind_keyContent {S : Singletons}
    {A : AllocOp} {E : Env}
    (hA : A.Admissible) (heff : (sourceStringEffects S A E).Spec S)
    (s1 : ParserState) (cacheable cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv1 : ParserInv S s1) (hcontent1 : ParserKeyCacheContent s1)
    (hcacheKeys : cacheKeys = true)
    (hlenEq : len = body.length)
    (hstart : bodyStart ≤ close) (hclose : close ≤ s1.n) :
    ScanKeyContentOutcome
      (parseStringPlainAfterFind (sourceStringEffects S A E) s1
        cacheable cacheKeys high close bodyStart len body) := by
  unfold parseStringPlainAfterFind
  dsimp only
  by_cases hgate :
      (cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true
  · simp only [if_pos hgate]
    have hlenBody : len ≤ body.length := by omega
    cases hkl : (sourceStringEffects S A E).cacheLookup s1 body len with
    | mk opt s2 =>
        have hcl := pskc_source_cacheLookup_content (S := S) (A := A) (E := E)
          (s := s1) hinv1 hcontent1 body len hlenBody
        rw [hkl] at hcl
        dsimp only at hcl
        rcases hcl with ⟨hinv2, hcontent2, _, _, hsnk2⟩
        have hspecCL := heff.cacheLookup_spec (s := s1) (bytes := body)
          (len := len) hinv1 hlenBody
        dsimp only at hspecCL
        rw [hkl] at hspecCL
        dsimp only at hspecCL
        rcases hspecCL with ⟨_, hdoc2, hn2eq, _⟩
        have hclose2 : close ≤ s2.n := by
          rw [hn2eq]
          exact hclose
        cases hopt : opt with
        | none =>
            exact parseStringPlainConstruct_keyContent (S := S) (A := A) (E := E)
              hA heff s2 cacheable cacheKeys high close bodyStart len body
              hinv2 hcontent2 hcacheKeys hlenEq hstart hclose2
        | some key =>
            have hklHit : (sourceStringEffects S A E).cacheLookup s1 body len =
                (some key, s2) := by
              simpa [hopt] using hkl
            have hhit := sourceStringEffects_cacheLookup_hit_agreement
              (S := S) (A := A) (E := E) hinv1 hcontent1
            have hhitFacts := hhit.1 body len key s1 s2 rfl rfl hklHit
            rcases hhitFacts with ⟨c, ps, hlook1, hobjc, hpts, hbn⟩
            have hinvEqCL : s2.snk.base.refs.inv = s1.snk.base.refs.inv :=
              congrArg (fun st : FusedDomState => st.base.refs.inv) hsnk2
            have hlook2 : s2.snk.base.refs.inv.heap.lookup key = some c := by
              rw [hinvEqCL]
              exact hlook1
            have hlive2 : s2.snk.base.refs.inv.heap.live key = true := by
              simp [Heap.live, hlook2]
            cases hpc : (sourceStringEffects S A E).pushCached s2 key with
            | mk s3 res =>
                cases res with
                | error f =>
                    simp only [hpc]
                    have hk := pushCached_keyHeap (S := S)
                      (effects := sourceStringEffects S A E) heff
                      (s := s2) (s' := s3) (obj := key) (res := .error f)
                      hinv2 hlive2 hpc
                    have hcontent3 :=
                      ParserKeyCacheContent.of_keyCacheFrame hcontent2 hk.2 hk.1
                    change ParserKeyCacheContent s3
                    exact hcontent3
                | ok u =>
                    cases u
                    simp only [hpc]
                    have hk := pushCached_keyHeap (S := S)
                      (effects := sourceStringEffects S A E) heff
                      (s := s2) (s' := s3) (obj := key) (res := .ok ())
                      hinv2 hlive2 hpc
                    have hcontent3 :=
                      ParserKeyCacheContent.of_keyCacheFrame hcontent2 hk.2 hk.1
                    have hinv3 : ParserInv S s3 :=
                      pushCached_inv (S := S)
                        (effects := sourceStringEffects S A E) heff
                        hinv2 hlive2 hpc
                    have hdec3 : ∃ (c : HeapObject) (ps : PyStr),
                        s3.snk.base.refs.inv.heap.lookup key = some c ∧
                        c.obj = .str ps ∧
                        parserKeyBytesCodePoints? (body.take len) =
                          some ps.codePoints ∧
                        ModelFused.bodyNonchar
                          (ByteString.literal (body.take len)) 0 len =
                          none := by
                      rcases hk.2 key c hlook2 with ⟨c', hlook', hobj'⟩
                      exact ⟨c', ps, hlook', by rw [hobj']; exact hobjc,
                        hpts, hbn⟩
                    by_cases hcacheable : cacheable = true
                    · rw [if_pos hcacheable]
                      have hcontentR :=
                        parserRememberKeyInv_keyCacheContent (S := S) (A := A)
                          hA hinv3 hcontent3 hdec3
                      change ParserKeyCacheContent
                        { (sourceStringEffects S A E).rememberKey s3 body len key with
                            i := close + 1 }
                      exact ParserKeyCacheContent.preserve_of_frames hcontentR
                        (HeapObjPres.of_inv_eq rfl) rfl rfl
                    · rw [if_neg hcacheable]
                      change ParserKeyCacheContent { s3 with i := close + 1 }
                      exact ParserKeyCacheContent.preserve_of_frames hcontent3
                        (HeapObjPres.of_inv_eq rfl) rfl rfl
  · simp only [if_neg hgate]
    exact parseStringPlainConstruct_keyContent (S := S) (A := A) (E := E)
      hA heff s1 cacheable cacheKeys high close bodyStart len body
      hinv1 hcontent1 hcacheKeys hlenEq hstart hclose

private theorem parseStringPlainSource_keyContent {S : Singletons}
    {A : AllocOp} {E : Env}
    (hA : A.Admissible) (heff : (sourceStringEffects S A E).Spec S)
    (s0 : ParserState) (cacheKeys high : Bool)
    (close bodyStart len : Nat) (body : List UInt8)
    (hinv0 : ParserInv S s0) (hcontent0 : ParserKeyCacheContent s0)
    (hcacheKeys : cacheKeys = true)
    (hlenEq : len = body.length)
    (hstart : bodyStart ≤ close) (hclose : close ≤ s0.n) :
    ScanKeyContentOutcome
      (parseStringPlainSource (sourceStringEffects S A E) s0 cacheKeys
        high close bodyStart len body) := by
  unfold parseStringPlainSource
  dsimp only
  simp only [if_pos hcacheKeys]
  by_cases husable :
      (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0) = true
  · rw [if_pos husable]
    cases hfk : FusedFindKeyDenotes s0.snk.base body len with
    | mk opt bstate =>
        try dsimp only
        generalize hs1 :
            ({ s0 with snk := { s0.snk with base := bstate } } : ParserState) = s1
        have hfkSnd : bstate =
            (FusedFindKeyDenotes s0.snk.base body len).2 :=
          (congrArg Prod.snd hfk).symm
        have hfkFst : opt =
            (FusedFindKeyDenotes s0.snk.base body len).1 :=
          (congrArg Prod.fst hfk).symm
        have hsEq : s1 =
            { s0 with snk := { s0.snk with base :=
              (FusedFindKeyDenotes s0.snk.base body len).2 } } := by
          rw [<- hs1]
          exact congrArg (fun b => ({ s0 with snk :=
            { s0.snk with base := b } } : ParserState)) hfkSnd
        have hcontentBase := FusedFindKeyDenotes_state_keyCacheContent
          (s := s0) (bytes := body) (len := len) hcontent0
        have hcontent1 : ParserKeyCacheContent s1 := by
          simpa [hsEq] using hcontentBase
        have hf := fusedFindKey_parserInv (S := S) (s := s0)
          hinv0 body len
        dsimp only at hf
        rcases hf with ⟨hinv1Exp, hsr1Exp, hliveExp⟩
        have hinv1 : ParserInv S s1 := by
          simpa [hsEq] using hinv1Exp
        have hliveOpt : ∀ key : ObjId, opt = some key ->
            s1.snk.base.refs.inv.heap.live key = true := by
          intro key hkey
          have hkey' :
              (FusedFindKeyDenotes s0.snk.base body len).1 = some key := by
            rw [<- hfkFst]
            exact hkey
          have hl := hliveExp key hkey'
          simpa [hsEq] using hl
        have hclose1 : close ≤ s1.n := by
          simpa [hsEq] using hclose
        cases opt with
        | some key =>
            try dsimp only
            cases hpc : (sourceStringEffects S A E).pushCached s1 key with
            | mk s2 res =>
                cases res with
                | error f =>
                    try dsimp only
                    have hliveKey := hliveOpt key rfl
                    have hk := pushCached_keyHeap (S := S)
                      (effects := sourceStringEffects S A E) heff
                      (s := s1) (s' := s2) (obj := key) (res := .error f)
                      hinv1 hliveKey hpc
                    have hcontent2 :=
                      ParserKeyCacheContent.of_keyCacheFrame hcontent1 hk.2 hk.1
                    simpa [ScanKeyContentOutcome] using hcontent2
                | ok u =>
                    cases u
                    try dsimp only
                    have hliveKey := hliveOpt key rfl
                    have hk := pushCached_keyHeap (S := S)
                      (effects := sourceStringEffects S A E) heff
                      (s := s1) (s' := s2) (obj := key) (res := .ok ())
                      hinv1 hliveKey hpc
                    have hcontent2 :=
                      ParserKeyCacheContent.of_keyCacheFrame hcontent1 hk.2 hk.1
                    simp only [ScanKeyContentOutcome]
                    exact ParserKeyCacheContent.preserve_of_frames hcontent2
                      (HeapObjPres.of_inv_eq rfl) rfl rfl
        | none =>
            try dsimp only
            have haf := parseStringPlainAfterFind_keyContent (S := S)
              (A := A) (E := E) hA heff s1
              (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
              cacheKeys high close bodyStart len body hinv1 hcontent1
              hcacheKeys hlenEq hstart hclose1
            exact haf
  · rw [if_neg husable]
    exact parseStringPlainAfterFind_keyContent (S := S) (A := A) (E := E)
      hA heff s0 (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
      cacheKeys high close bodyStart len body hinv0 hcontent0
      hcacheKeys hlenEq hstart hclose

theorem parseStringSource_keyCacheContent_true {S : Singletons}
    {A : AllocOp} {E : Env}
    (hA : A.Admissible) (heff : (sourceStringEffects S A E).Spec S)
    (s : ParserState) (hinv : ParserInv S s)
    (hcontent : ParserKeyCacheContent s) :
    match parseStringSource (sourceStringEffects S A E) s true with
    | .ok t => ParserKeyCacheContent t
    | .error t _ => ParserKeyCacheContent t
    | .outOfFuel _ => False := by
  unfold parseStringSource
  dsimp only
  cases hs : parserStringScanSource (sourceStringEffects S A E) s s.i with
  | accepted s' =>
      simp only [hs]
      have hscan := parserStringScanSource_keyHeap
        (effects := sourceStringEffects S A E) heff s s.i hinv
      rw [hs] at hscan
      have hk : KeyHeapFrame s s' := by
        simpa [ParserStringScanKeyHeap] using hscan
      exact ParserKeyCacheContent.of_keyCacheFrame hcontent hk.2 hk.1
  | error s' e =>
      simp only [hs]
      have hscan := parserStringScanSource_keyHeap
        (effects := sourceStringEffects S A E) heff s s.i hinv
      rw [hs] at hscan
      have hk : KeyHeapFrame s s' := by
        simpa [ParserStringScanKeyHeap] using hscan
      exact ParserKeyCacheContent.of_keyCacheFrame hcontent hk.2 hk.1
  | done s0 close special high =>
      simp only [hs]
      have hscan := parserStringScanSource_keyHeap
        (effects := sourceStringEffects S A E) heff s s.i hinv
      rw [hs] at hscan
      have hk0 : KeyHeapFrame s s0 := by
        simpa [ParserStringScanKeyHeap] using hscan
      have hcontent0 :=
        ParserKeyCacheContent.of_keyCacheFrame hcontent hk0.2 hk0.1
      have hshape := parserStringScanSource_shape
        (effects := sourceStringEffects S A E) heff s s.i hinv
      rw [hs] at hshape
      rcases hshape with ⟨hsrDone, hinv0, hdocEq, hnEq, hstart, hcloseScan⟩
      have hclosele : close ≤ s0.n := by
        have h0n : s0.n = s.n := hnEq
        omega
      have hbodyLen := parserBodyBytes_length_local (s := s0)
        (bodyStart := s.i + 1) (close := close)
        hinv0.docShape hstart hclosele
      by_cases hspecial : ¬ special
      · rw [if_pos hspecial]
        have hplain := parseStringPlainSource_keyContent (S := S) (A := A)
          (E := E) hA heff s0 true high close (s.i + 1)
          (close - (s.i + 1)) (parserBodyBytes s0 (s.i + 1) close)
          hinv0 hcontent0 rfl hbodyLen.symm hstart hclosele
        exact hplain
      · rw [if_neg hspecial]
        have hstg := parseEscapedStagedSource_content
          (effects := sourceStringEffects S A E) heff s0 s.i (s.i + 1)
          close hinv0 hcontent0 hclosele
        exact hstg

theorem sourceStringEffects_parseStringSource_keyCacheContent {S : Singletons}
    {A : AllocOp} {E : Env}
    (hA : A.Admissible) (heff : (sourceStringEffects S A E).Spec S)
    {s : ParserState} {cacheKeys : Bool}
    {r : ScanOutcome ParserState}
    (hinv : ParserInv S s) (hcontent : ParserKeyCacheContent s)
    (h : parseStringSource (sourceStringEffects S A E) s cacheKeys = r) :
    match r with
    | .ok t => ParserKeyCacheContent t
    | .error t _ => ParserKeyCacheContent t
    | .outOfFuel _ => False := by
  cases cacheKeys with
  | false =>
      have hf := parseStringSource_keyCacheContent (sourceStringEffects S A E)
        heff s hinv hcontent
      rw [h] at hf
      cases r with
      | ok t =>
          have hf' : ParserKeyCacheFrame s t ∧ ParserKeyCacheContent t := by
            simpa using hf
          exact hf'.2
      | error t e =>
          have hf' : ParserKeyCacheFrame s t ∧ ParserKeyCacheContent t := by
            simpa using hf
          exact hf'.2
      | outOfFuel t =>
          simpa using hf
  | true =>
      have ht := parseStringSource_keyCacheContent_true (S := S) (A := A)
        (E := E) hA heff s hinv hcontent
      rw [h] at ht
      cases r with
      | ok t =>
          have ht' : ParserKeyCacheContent t := by simpa using ht
          exact ht'
      | error t e =>
          have ht' : ParserKeyCacheContent t := by simpa using ht
          exact ht'
      | outOfFuel t =>
          simpa using ht

/-! ## String call contract helpers -/

private theorem cs_pushBuilt_pre_ok {S : Singletons} {s : ParserState} {o : ObjId}
    (h : o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids) :
    ∀ x : ObjId, (Except.ok o : Except Fail ObjId) = .ok x →
      x ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs x + 1 ≤ s.snk.base.refs.inv.owned.occurs x ∧
      x ∉ s.keyCache.ids := by
  intro x hx
  injection hx with hEq
  subst hEq
  exact h

private theorem cs_pushBuilt_pre_err {S : Singletons} {s : ParserState}
    {f : Fail} :
    ∀ x : ObjId, (Except.error f : Except Fail ObjId) = .ok x →
      x ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs x + 1 ≤ s.snk.base.refs.inv.owned.occurs x ∧
      x ∉ s.keyCache.ids := by
  intro x hx
  cases hx

private theorem cs_newAscii_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newAscii s bytes = .ok (s', o)) :
    ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.cacheOn = s.cacheOn ∧
    s'.i = s.i ∧ s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.keyCache = s.keyCache ∧
    s'.snk.base.pending = s.snk.base.pending ∧
    (∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) := by
  have hok := heff.newAscii_ok hinv h
  unfold ParserNewAsciiStringOk at hok
  rcases hok with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound,
    hcell, hms, himg, hinv', hi, href, hsaw, hkc, hco, hframes, hrecv⟩
  rcases himg with ⟨cellW, hmemNone, hmemEq, hmemWF, hotherMem, hdocW,
    hnW, hstorage, hcontent⟩
  refine ⟨hinv', hdocW, hnW, hco, hi, href, hsaw, hkc,
    ParserStringReceiverFrame.pending_eq hrecv, ?_⟩
  exact unicodeNewSuccess_heapPres hsucc

private theorem cs_newUnicodeKnown_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeKnown s bytes nchars maxchar = .ok (s', o)) :
    ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.cacheOn = s.cacheOn ∧
    s'.i = s.i ∧ s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.keyCache = s.keyCache ∧
    s'.snk.base.pending = s.snk.base.pending ∧
    (∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) := by
  have hok := heff.newUnicodeKnown_ok hinv h
  unfold ParserNewUnicodeKnownOk at hok
  rcases hok with ⟨r, out, st, cs, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, himg, h14, h15, h16, h17, h18, h19, h20, hrecv⟩
  rcases himg with ⟨cellW, hmemNone, hmemEq, hmemWF, hotherMem, hdocW,
    hnW, hstorage, hcontent⟩
  refine ⟨h14, hdocW, hnW, h19, h15, h16, h17, h18,
    ParserStringReceiverFrame.pending_eq hrecv, ?_⟩
  exact unicodeNewSuccess_heapPres h1

private theorem cs_newUnicodeFromCodes_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {codes : List Nat} {nchars maxchar : Nat}
    {o : ObjId} (hinv : ParserInv S s)
    (h : effects.newUnicodeFromCodes s codes nchars maxchar = .ok (s', o)) :
    ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.cacheOn = s.cacheOn ∧
    s'.i = s.i ∧ s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.keyCache = s.keyCache ∧
    s'.snk.base.pending = s.snk.base.pending ∧
    (o ∉ s'.snk.base.refs.inv.errRefs ∧
      s'.snk.trackedOccurs o + 1 ≤
        s'.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s'.keyCache.ids) ∧
    (∀ (x : ObjId) (c : HeapObject),
      s.snk.base.refs.inv.heap.lookup x = some c →
      ∃ c' : HeapObject,
        s'.snk.base.refs.inv.heap.lookup x = some c' ∧ c'.obj = c.obj) := by
  have hok := heff.newUnicodeFromCodes_ok hinv h
  unfold ParserNewUnicodeFromCodesOk at hok
  rcases hok with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, himg, h17, h18, h19,
    h20, h21, h22, h23, hrecv⟩
  rcases himg with ⟨cellW, hmemNone, hmemEq, hmemWF, hotherMem, hdocW,
    hnW, hstorage, hcontent⟩
  have hpre := unicodeNewSuccess_push_pre hinv h1 hrecv h21
  refine ⟨h17, hdocW, hnW, h22, h18, h19, h20, h21,
    ParserStringReceiverFrame.pending_eq hrecv, hpre, ?_⟩
  exact unicodeNewSuccess_heapPres h1

private theorem cs_pushBuilt_frame {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {built : Except Fail ObjId}
    {r : Except Fail Unit} (hinv : ParserInv S s)
    (hpre : ∀ o : ObjId, built = .ok o →
      o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤ s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids)
    (h : effects.pushBuilt s built = (s', r)) :
    ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache := by
  obtain ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hk, _, _, _, _, _, _, _,
    _⟩ :=
    heff.pushBuilt_spec hinv hpre h
  exact ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hk⟩

private theorem cs_pushCached_frame {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {obj : ObjId} {res : Except Fail Unit}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (h : effects.pushCached s obj = (s', res)) :
    ParserInv S s' ∧ s'.snk.base.frames = s.snk.base.frames ∧
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache := by
  obtain ⟨hInv, hfr, hdoc, hn, hi, href, hsaw, hco, hk, _, _, _, _⟩ :=
    heff.pushCached_spec hinv hlive h
  exact ⟨hInv, hfr, hdoc, hn, hi, href, hsaw, hco, hk⟩

private theorem cs_rememberKey_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hinv : ParserInv S s)
    (hlive : s.snk.base.refs.inv.heap.live obj = true) :
    let out := effects.rememberKey s bytes len obj
    ParserInv S out ∧ out.doc = s.doc ∧ out.n = s.n ∧ out.i = s.i ∧
    out.refusal = s.refusal ∧ out.sawHigh = s.sawHigh ∧
    out.cacheOn = s.cacheOn ∧ out.keyCache = s.keyCache ∧
    out.snk.base.refs.stack = s.snk.base.refs.stack ∧
    out.snk.base.refs.root = s.snk.base.refs.root ∧
    out.snk.base.frames = s.snk.base.frames ∧
    out.snk.base.refs.inv.errRefs = s.snk.base.refs.inv.errRefs ∧
    HeapObjPres s out ∧
    (∀ x : ObjId, x ≠ obj →
      out.snk.base.refs.inv.owned.occurs x =
        s.snk.base.refs.inv.owned.occurs x) := by
  have hs := heff.rememberKey_spec s bytes len obj hinv hlive
  dsimp only at hs
  obtain ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hk, hstk, hrt, hfrm,
    _hpend, herr, hHeap, hOwn⟩ := hs
  exact ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hk, hstk, hrt, hfrm,
    herr, hHeap, hOwn⟩

private theorem cs_cacheLookup_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat}
    (hinv : ParserInv S s) (hlen : len ≤ bytes.length) :
    let out := effects.cacheLookup s bytes len
    ParserInv S out.2 ∧ out.2.doc = s.doc ∧ out.2.n = s.n ∧ out.2.i = s.i ∧
    out.2.refusal = s.refusal ∧ out.2.sawHigh = s.sawHigh ∧
    out.2.cacheOn = s.cacheOn ∧ out.2.snk = s.snk ∧ out.2.mem = s.mem ∧
    out.2.keyCache.single = s.keyCache.single ∧
    out.2.keyCache.table = s.keyCache.table ∧
    out.2.keyCache.ids = s.keyCache.ids ∧
    out.2.keyCache.tornDown = s.keyCache.tornDown ∧
    (s.keyCache.enabled = false → out.2.keyCache.enabled = false) ∧
    (∀ key : ObjId, out.1 = some key → key ∈ s.keyCache.ids) ∧
    HeapObjPres s out.2 := by
  have hs := heff.cacheLookup_spec (s := s) (bytes := bytes) (len := len)
    hinv hlen
  dsimp only at hs
  obtain ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hsnk, hmem, hsingle,
    htable, hids, htorn, hen, hmemKey⟩ := hs
  refine ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hsnk, hmem, hsingle,
    htable, hids, htorn, hen, hmemKey, ?_⟩
  apply HeapObjPres.of_inv_eq
  exact congrArg (fun st : FusedDomState => st.base.refs.inv) hsnk

private theorem cs_cacheStore_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    (hinv : ParserInv S s) (hlen : len ≤ bytes.length)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (herrObj : obj ∉ s.snk.base.refs.inv.errRefs) :
    let out := effects.cacheStore s bytes len obj
    ParserInv S out ∧ out.doc = s.doc ∧ out.n = s.n ∧ out.i = s.i ∧
    out.refusal = s.refusal ∧ out.sawHigh = s.sawHigh ∧
    out.cacheOn = s.cacheOn ∧
    out.keyCache.enabled = s.keyCache.enabled ∧
    out.keyCache.misses = s.keyCache.misses ∧
    out.keyCache.tornDown = s.keyCache.tornDown ∧
    out.keyCache.single.length = keyCacheSingleLen ∧
    out.keyCache.table.length = keyCacheSlots ∧
    out.snk.base.refs.stack = s.snk.base.refs.stack ∧
    out.snk.base.refs.root = s.snk.base.refs.root ∧
    out.snk.base.frames = s.snk.base.frames ∧
    HeapEvictPres s out bytes len := by
  have hs := heff.cacheStore_spec (s := s) (bytes := bytes) (len := len)
    (obj := obj) hinv hlen hlive herrObj
  dsimp only at hs
  obtain ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hen, hmiss, htorn,
    hslen, htlen, hstk, hrt, hfrm, _hpend, hHeap⟩ := hs
  exact ⟨hInv, hdoc, hn, hi, href, hsaw, hco, hen, hmiss, htorn,
    hslen, htlen, hstk, hrt, hfrm, hHeap⟩

private theorem cs_keyCacheFrame_of_eq {S : Singletons} {cacheKeys : Bool}
    {s t : ParserState} (hinvT : ParserInv S t)
    (h : t.keyCache = s.keyCache) :
    ParserKeyCacheFrameOrUpdate cacheKeys s t := by
  cases cacheKeys with
  | false => exact h
  | true =>
      refine ⟨(congrArg GlobalKeyCache.tornDown h), ?_,
        hinvT.keyCacheValid.single_len, hinvT.keyCacheValid.table_len⟩
      intro hf
      rw [h]
      exact hf

private theorem cs_keyCacheFrame_trans {S : Singletons} {cacheKeys : Bool}
    {s t u : ParserState}
    (h1 : ParserKeyCacheFrameOrUpdate cacheKeys s t)
    (h2 : ParserKeyCacheFrameOrUpdate cacheKeys t u) :
    ParserKeyCacheFrameOrUpdate cacheKeys s u := by
  cases cacheKeys with
  | false => exact h2.trans h1
  | true =>
      rcases h1 with ⟨ht1, he1, hs1, hb1⟩
      rcases h2 with ⟨ht2, he2, hs2, hb2⟩
      refine ⟨ht2.trans ht1, ?_, hs2, hb2⟩
      intro hf
      exact he2 (he1 hf)

private def CsOkSpec (S : Singletons) (cacheKeys : Bool)
    (s t : ParserState) : Prop :=
  ParserInv S t ∧ t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
  s.i < t.i ∧ t.i ≤ s.n ∧ t.refusal = s.refusal ∧
  ParserSawHighMonotone s t ∧ ParserKeyCacheFrameOrUpdate cacheKeys s t

private def CsErrSpec (S : Singletons) (cacheKeys : Bool)
    (s t : ParserState) (e : ScanError) : Prop :=
  ParserInv S t ∧ t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
  t.i = s.i ∧ ParserRefusalThread s (.error t e) ∧
  ParserSawHighMonotone s t ∧ ParserKeyCacheFrameOrUpdate cacheKeys s t

private def CsOutcomeSpec (S : Singletons) (cacheKeys : Bool)
    (s : ParserState) (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok t => CsOkSpec S cacheKeys s t
  | .error t e => CsErrSpec S cacheKeys s t e
  | .outOfFuel _ => False

private def CsFlatOkSpec (S : Singletons) (cacheKeys : Bool)
    (s t : ParserState) : Prop :=
  ParserInv S t ∧ t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
  t.i = s.i ∧ t.refusal = s.refusal ∧
  ParserSawHighMonotone s t ∧ ParserKeyCacheFrameOrUpdate cacheKeys s t

private def CsFlatOutcomeSpec (S : Singletons) (cacheKeys : Bool)
    (s : ParserState) (r : ScanOutcome ParserState) : Prop :=
  match r with
  | .ok t => CsFlatOkSpec S cacheKeys s t
  | .error t e => CsErrSpec S cacheKeys s t e
  | .outOfFuel _ => False

private theorem cs_error_nonrefused {S : Singletons} {cacheKeys : Bool}
    {s t : ParserState} {e : ScanError}
    (hinv : ParserInv S t) (hdoc : t.doc = s.doc) (hn : t.n = s.n)
    (hco : t.cacheOn = s.cacheOn) (hi : t.i = s.i)
    (href : t.refusal = s.refusal) (hne : e ≠ .refused)
    (hsaw : ParserSawHighMonotone s t)
    (hkc : ParserKeyCacheFrameOrUpdate cacheKeys s t) :
    CsErrSpec S cacheKeys s t e :=
  ⟨hinv, hdoc, hn, hco, hi, ParserRefusalThread.of_error hne href,
    hsaw, hkc⟩

private theorem cs_parserFailSource {S : Singletons} {cacheKeys : Bool}
    (s : ParserState) (hinv : ParserInv S s) {reason offset : Nat}
    (hoff : offset ≤ s.n) :
    CsErrSpec S cacheKeys s (parserFailSource s reason offset).1 .refused := by
  unfold parserFailSource
  dsimp only
  have hinvT : ParserInv S
      { s with refusal :=
          { reason := reason, offset := offset, depth := false } } :=
    parserInv_set_refusal (S := S) hinv (depth := false) hoff
      (fun h => by cases h)
  refine ⟨hinvT, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact ParserRefusalThread.of_error_refused hinvT.refusalWellFormed
  · intro hs
    exact hs
  · exact cs_keyCacheFrame_of_eq hinvT rfl

private theorem cs_parserFailOutcome {S : Singletons} {cacheKeys : Bool}
    (s : ParserState) (hinv : ParserInv S s) {reason offset : Nat}
    (hoff : offset ≤ s.n) :
    CsOutcomeSpec S cacheKeys s (parserFailOutcome s reason offset) := by
  unfold parserFailOutcome
  exact cs_parserFailSource s hinv hoff (cacheKeys := cacheKeys)

private theorem cs_stagedFinish {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {codes : List Nat} {o maxchar close : Nat}
    {cacheKeys : Bool} (hinv : ParserInv S s)
    (hlo : s.i < close + 1) (hhi : close + 1 ≤ s.n) :
    CsOutcomeSpec S cacheKeys s
      (stagedFinish effects s codes o maxchar close) := by
  unfold stagedFinish
  dsimp only
  cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt s (.error f) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              have hshape := pushBuilt_errorBuilt_shape (S := S)
                (effects := effects) heff (s := s) (s' := s2)
                (f := f) (r := .error f2) hinv hpb
              rcases hshape with
                ⟨hno, hInv2, hstk2, hrt2, hfrm2, hHeap2, hOwn2⟩
              have hfr := cs_pushBuilt_frame (effects := effects) heff
                (s := s) (s' := s2) (built := .error f)
                (r := .error f2) hinv (cs_pushBuilt_pre_err (S := S)) hpb
              rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2, hsaw2,
                hco2, hk2⟩
              have he : ScanError.ofFail f2 = .noMemory := by
                rw [hno]
                rfl
              have hne : (ScanError.ofFail f2) ≠ .refused := by
                rw [he]
                decide
              refine cs_error_nonrefused (S := S) (cacheKeys := cacheKeys)
                (s := s) (t := s2) (e := ScanError.ofFail f2)
                hInv2b hdoc2 hn2 hco2 hi2 href2 hne ?_
                (cs_keyCacheFrame_of_eq hInv2b hk2)
              intro hs
              rw [hsaw2]
              exact hs
          | ok u =>
              cases u
              dsimp only
              have hshape := pushBuilt_errorBuilt_shape (S := S)
                (effects := effects) heff (s := s) (s' := s2)
                (f := f) (r := .ok ()) hinv hpb
              rcases hshape with
                ⟨hInv2, hstk2, hrt2, hfrm2, hslot2, hHeap2, hOwn2⟩
              have hfr := cs_pushBuilt_frame (effects := effects) heff
                (s := s) (s' := s2) (built := .error f)
                (r := .ok ()) hinv (cs_pushBuilt_pre_err (S := S)) hpb
              rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2, hsaw2,
                hco2, hk2⟩
              have hhi2 : close + 1 ≤ s2.n := by rw [hn2]; exact hhi
              have hinvT : ParserInv S { s2 with i := close + 1 } :=
                parserInv_set_i (S := S) hInv2b hhi2
              refine ⟨hinvT, hdoc2, hn2, hco2, ?_, ?_, href2, ?_, ?_⟩
              · simp only [hi2]
                exact hlo
              · simp only [hn2]
                exact hhi
              · intro hs
                show ({ s2 with i := close + 1 } : ParserState).sawHigh = true
                rw [hsaw2]
                exact hs
              · exact cs_keyCacheFrame_of_eq hinvT hk2
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      dsimp only
      obtain ⟨hInv1, hdoc1, hn1, hco1, hi1, href1, hsaw1, hk1,
        hpend1, hpre1, hheap1⟩ :=
        cs_newUnicodeFromCodes_full (effects := effects) heff (s := s)
          (s' := s1) (codes := codes) (nchars := o) (maxchar := maxchar)
          (o := obj) hinv hnc
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              have hshape := pushBuilt_ok_shape (S := S)
                (effects := effects) heff (s := s1) (s' := s2)
                (o := obj) (r := .error f2) hInv1 hpre1 hpb
              rcases hshape with
                ⟨hno, hInv2, hstk2, hrt2, hfrm2, hHeap2, hOwn2⟩
              have hfr := cs_pushBuilt_frame (effects := effects) heff
                (s := s1) (s' := s2) (built := .ok obj)
                (r := .error f2) hInv1 (cs_pushBuilt_pre_ok (S := S) hpre1) hpb
              rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2, hsaw2,
                hco2, hk2⟩
              have he : ScanError.ofFail f2 = .noMemory := by rw [hno]; rfl
              have hne : ScanError.ofFail f2 ≠ .refused := by
                rw [he]; decide
              refine cs_error_nonrefused (S := S) (cacheKeys := cacheKeys)
                (s := s) (t := s2) (e := ScanError.ofFail f2)
                hInv2b (by rw [hdoc2, hdoc1]) (by rw [hn2, hn1]) (by rw [hco2, hco1])
                (by rw [hi2, hi1]) (by rw [href2, href1]) hne ?_
                (cs_keyCacheFrame_of_eq hInv2b (by rw [hk2, hk1]))
              intro hs
              rw [hsaw2, hsaw1]
              exact hs
          | ok u =>
              cases u
              dsimp only
              have hshape := pushBuilt_ok_shape (S := S)
                (effects := effects) heff (s := s1) (s' := s2)
                (o := obj) (r := .ok ()) hInv1 hpre1 hpb
              rcases hshape with
                ⟨hInv2, hstk2, hrt2, hfrm2, hroot2, herr2, hheap2, hown2⟩
              have hfr := cs_pushBuilt_frame (effects := effects) heff
                (s := s1) (s' := s2) (built := .ok obj)
                (r := .ok ()) hInv1 (cs_pushBuilt_pre_ok (S := S) hpre1) hpb
              rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2, hsaw2,
                hco2, hk2⟩
              have hhi2 : close + 1 ≤ s2.n := by rw [hn2, hn1]; exact hhi
              have hinvT : ParserInv S { s2 with i := close + 1 } :=
                parserInv_set_i (S := S) hInv2b hhi2
              refine ⟨hinvT, by rw [hdoc2, hdoc1], by rw [hn2, hn1],
                by rw [hco2, hco1], ?_, ?_, ?_, ?_, ?_⟩
              · simp only [hi2, hi1]
                exact hlo
              · simp only [hn2, hn1]
                exact hhi
              · rw [href2, href1]
              · intro hs
                show ({ s2 with i := close + 1 } : ParserState).sawHigh = true
                rw [hsaw2, hsaw1]
                exact hs
              · exact cs_keyCacheFrame_of_eq hinvT (by rw [hk2, hk1])

private def CsFastSpec (S : Singletons) (s : ParserState) :
    FastEscapedResult → Prop
  | .accepted t =>
      ParserInv S t ∧ t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
      s.i < t.i ∧ t.i ≤ s.n ∧ t.refusal = s.refusal ∧
      ParserSawHighMonotone s t ∧ t.keyCache = s.keyCache
  | .declined t => t = s
  | .failed t e =>
      ParserInv S t ∧ t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
      t.i = s.i ∧ ParserRefusalThread s (.error t e) ∧
      ParserSawHighMonotone s t ∧ t.keyCache = s.keyCache

private theorem cs_fastEscRes_next_ge {s : ParserState} {i hi cp next : Nat}
    (h : (if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
            if 0xDC00 ≤ hi then none
            else if (i + 1 + 5) + 1 ≥ s.n then none
            else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
            else if (i + 1 + 5) + 5 ≥ s.n then none
            else
              match parserHex4At s ((i + 1 + 5) + 2) with
              | none => none
              | some lo =>
                  if lo < 0xDC00 ∨ lo > 0xDFFF then none
                  else
                    some (0x10000 +
                      ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                      (i + 1 + 5) + 6)
          else some (hi, i + 1 + 5)) = some (cp, next)) :
    i ≤ next := by
  by_cases hsur : 0xD800 ≤ hi ∧ hi ≤ 0xDFFF
  · rw [if_pos hsur] at h
    by_cases hdc : 0xDC00 ≤ hi
    · simp [hdc] at h
    · rw [if_neg hdc] at h
      by_cases hge1 : (i + 1 + 5) + 1 ≥ s.n
      · simp [hge1] at h
      · rw [if_neg hge1] at h
        by_cases hne : parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
            parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75
        · simp [hne] at h
        · rw [if_neg hne] at h
          by_cases hge2 : (i + 1 + 5) + 5 ≥ s.n
          · simp [hge2] at h
          · rw [if_neg hge2] at h
            cases hx : parserHex4At s ((i + 1 + 5) + 2) with
            | none => simp [hx] at h
            | some lo =>
                rw [hx] at h
                by_cases hlo : lo < 0xDC00 ∨ lo > 0xDFFF
                · simp [hlo] at h
                · simp only [if_neg hlo] at h
                  injection h with hpair
                  injection hpair with _ hnext
                  omega
  · rw [if_neg hsur] at h
    injection h with hpair
    injection hpair with _ hnext
    omega

private theorem cs_fastEscapedAux {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (codes : List Nat) (rawHigh : Bool),
      ParserInv S s → s.i ≤ i →
      CsFastSpec S s
        (fastEscapedAux effects q fuel s i o maxchar codes rawHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar codes rawHigh hinv hsi
      simp only [fastEscapedAux]
      rfl
  | succ fuel ih =>
      intro s i o maxchar codes rawHigh hinv hsi
      simp only [fastEscapedAux]
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge]
        rfl
      · simp only [if_neg hge]
        have hilt : i < s.n := by omega
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc]
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc]
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb]
                      have hshape := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s) (s' := s2)
                        (f := f) (r := .error f2) hinv hpb
                      rcases hshape with
                        ⟨hno, hInv2, hstk2, hrt2, hfrm2, hHeap2, hOwn2⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := s) (s' := s2) (built := .error f)
                        (r := .error f2) hinv (cs_pushBuilt_pre_err (S := S)) hpb
                      rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                        hsaw2, hco2, hk2⟩
                      have he : ScanError.ofFail f2 = .noMemory := by
                        rw [hno]; rfl
                      have hne : ScanError.ofFail f2 ≠ .refused := by
                        rw [he]; decide
                      refine ⟨hInv2b, hdoc2, hn2, hco2, hi2, ?_, ?_, hk2⟩
                      · exact ParserRefusalThread.of_error hne href2
                      · intro hs
                        rw [hsaw2]
                        exact hs
                  | ok u =>
                      cases u
                      simp only [hpb]
                      have hshape := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s) (s' := s2)
                        (f := f) (r := .ok ()) hinv hpb
                      rcases hshape with
                        ⟨hInv2, hstk2, hrt2, hfrm2, hslot2, hHeap2, hOwn2⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := s) (s' := s2) (built := .error f)
                        (r := .ok ()) hinv (cs_pushBuilt_pre_err (S := S)) hpb
                      rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                        hsaw2, hco2, hk2⟩
                      have hi' : i + 1 ≤ s2.n := by rw [hn2]; omega
                      have hinvT : ParserInv S
                          { s2 with i := i + 1,
                                    sawHigh := s2.sawHigh || rawHigh } :=
                        parserInv_set_i_sawHigh (S := S) hInv2b hi'
                      refine ⟨hinvT, hdoc2, hn2, hco2, ?_, ?_, href2, ?_, ?_⟩
                      · show s.i < i + 1
                        omega
                      · show i + 1 ≤ s.n
                        simpa [hn2] using hi'
                      · intro hs
                        show (s2.sawHigh || rawHigh) = true
                        rw [hsaw2]
                        simp [hs]
                      · show s2.keyCache = s.keyCache
                        exact hk2
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc]
              obtain ⟨hInv1, hdoc1, hn1, hco1, hi1, href1, hsaw1,
                hk1, hpend1, hpre1, hheap1⟩ :=
                cs_newUnicodeFromCodes_full (effects := effects) heff
                  (s := s) (s' := s1) (codes := codes) (nchars := o)
                  (maxchar := maxchar) (o := obj) hinv hnc
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb]
                      have hshape := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (o := obj) (r := .error f2) hInv1 hpre1 hpb
                      rcases hshape with
                        ⟨hno, hInv2, hstk2, hrt2, hfrm2, hHeap2, hOwn2⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := s1) (s' := s2) (built := .ok obj)
                        (r := .error f2) hInv1 (cs_pushBuilt_pre_ok (S := S) hpre1) hpb
                      rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                        hsaw2, hco2, hk2⟩
                      have he : ScanError.ofFail f2 = .noMemory := by
                        rw [hno]; rfl
                      have hne : ScanError.ofFail f2 ≠ .refused := by
                        rw [he]; decide
                      refine ⟨hInv2b, by rw [hdoc2, hdoc1],
                        by rw [hn2, hn1], by rw [hco2, hco1],
                        by rw [hi2, hi1], ?_, ?_, by rw [hk2, hk1]⟩
                      · exact ParserRefusalThread.of_error hne
                          (by rw [href2, href1])
                      · intro hs
                        rw [hsaw2, hsaw1]
                        exact hs
                  | ok u =>
                      cases u
                      simp only [hpb]
                      have hshape := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (o := obj) (r := .ok ()) hInv1 hpre1 hpb
                      rcases hshape with
                        ⟨hInv2, hstk2, hrt2, hfrm2, hroot2, herr2,
                          hheap2, hown2⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := s1) (s' := s2) (built := .ok obj)
                        (r := .ok ()) hInv1 (cs_pushBuilt_pre_ok (S := S) hpre1) hpb
                      rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                        hsaw2, hco2, hk2⟩
                      have hi' : i + 1 ≤ s2.n := by rw [hn2, hn1]; omega
                      have hinvT : ParserInv S
                          { s2 with i := i + 1,
                                    sawHigh := s2.sawHigh || rawHigh } :=
                        parserInv_set_i_sawHigh (S := S) hInv2b hi'
                      refine ⟨hinvT, by rw [hdoc2, hdoc1],
                        by rw [hn2, hn1], by rw [hco2, hco1], ?_, ?_,
                        by rw [href2, href1], ?_, by rw [hk2, hk1]⟩
                      · show s.i < i + 1
                        omega
                      · show i + 1 ≤ s.n
                        simpa [hn2, hn1] using hi'
                      · intro hs
                        show (s2.sawHigh || rawHigh) = true
                        rw [hsaw2, hsaw1]
                        simp [hs]
        · simp only [if_neg hc]
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl]
            rfl
          · simp only [if_neg hctrl]
            by_cases hne : parserDocByte s i ≠ 0x5C
            · simp only [if_pos hne]
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii]
                by_cases ho : o ≥ 64
                · simp only [if_pos ho]
                  rfl
                · simp only [if_neg ho]
                  exact ih s (i + 1) (o + 1) maxchar
                    (codes ++ [(parserDocByte s i).toNat]) rawHigh hinv
                    (Nat.le_succ_of_le hsi)
              · simp only [if_neg hascii]
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu]
                    rfl
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      rfl
                    · simp only [if_neg hnc]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        rfl
                      · simp only [if_neg ho]
                        exact ih s (i + k) (o + 1) (Nat.max maxchar cp)
                          (codes ++ [cp]) true hinv
                          (Nat.le_trans hsi (Nat.le_add_right i k))
            · simp only [if_neg hne]
              try dsimp only
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1]
                rfl
              · simp only [if_neg hi1]
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue]
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4]
                    rfl
                  · simp only [if_neg h4]
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx]
                        rfl
                    | some hi =>
                        simp only [hhx]
                        try dsimp only
                        let res :=
                          if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
                            if 0xDC00 ≤ hi then none
                            else if (i + 1 + 5) + 1 ≥ s.n then none
                            else if parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75 then none
                            else if (i + 1 + 5) + 5 ≥ s.n then none
                            else
                              match parserHex4At s ((i + 1 + 5) + 2) with
                              | none => none
                              | some lo =>
                                  if lo < 0xDC00 ∨ lo > 0xDFFF then none
                                  else
                                    some (0x10000 +
                                      ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                                      (i + 1 + 5) + 6)
                          else some (hi, i + 1 + 5)
                        change CsFastSpec S s
                          (match res with
                           | none => .declined s
                           | some (cp, next) =>
                               if IsNoncharacter cp then .declined s
                               else if o ≥ 64 then .declined s
                               else
                                 fastEscapedAux effects q fuel s next (o + 1)
                                   (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                   (codes ++ [cp]) rawHigh)
                        cases hres_val : res with
                        | none =>
                            simp only [hres_val]
                            rfl
                        | some p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hres_val]
                            have hnext_ge : i ≤ next :=
                              cs_fastEscRes_next_ge (s := s) (i := i)
                                (hi := hi) (cp := cp) (next := next)
                                (by simpa [res] using hres_val)
                            by_cases hnc : IsNoncharacter cp = true
                            · simp only [if_pos hnc]
                              rfl
                            · simp only [if_neg hnc]
                              by_cases ho : o ≥ 64
                              · simp only [if_pos ho]
                                rfl
                              · simp only [if_neg ho]
                                exact ih s next (o + 1)
                                  (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                                  (codes ++ [cp]) rawHigh hinv
                                  (Nat.le_trans hsi hnext_ge)
                · simp only [if_neg hue]
                  try dsimp only
                  generalize hcp_def :
                      (if parserDocByte s (i + 1) = 0x22 then some 0x22
                       else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                       else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                       else if parserDocByte s (i + 1) = 0x62 then some 0x08
                       else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                       else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                       else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                       else if parserDocByte s (i + 1) = 0x74 then some 0x09
                       else none) = cpOpt
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val]
                      rfl
                  | some cp =>
                      simp only [hcp_val]
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho]
                        rfl
                      · simp only [if_neg ho]
                        exact ih s (i + 1 + 1) (o + 1)
                          (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                          (codes ++ [cp]) rawHigh hinv (by omega)

private theorem cs_fastEscapedSource {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) (hq : q = s.i) :
    CsFastSpec S s (fastEscapedSource effects s q) := by
  unfold fastEscapedSource
  exact cs_fastEscapedAux (effects := effects) heff q (s.n + 1) s
    (q + 1) 0 0 [] false hinv (by omega)

private def CsSawFrame (s s' : ParserState) : Prop :=
  s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
  s'.refusal = s.refusal ∧ s'.cacheOn = s.cacheOn ∧
  s'.keyCache = s.keyCache ∧
  (s.sawHigh = true → s'.sawHigh = true)

private theorem CsSawFrame.refl (s : ParserState) : CsSawFrame s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

private theorem cs_keyCacheFrame_congr_base {S : Singletons}
    {cacheKeys : Bool} {s s' t : ParserState}
    (hk : s'.keyCache = s.keyCache)
    (h : ParserKeyCacheFrameOrUpdate cacheKeys s' t) :
    ParserKeyCacheFrameOrUpdate cacheKeys s t := by
  cases cacheKeys with
  | false => exact h.trans hk
  | true =>
      rcases h with ⟨ht, he, hs, hb⟩
      refine ⟨ht.trans (congrArg GlobalKeyCache.tornDown hk), ?_, hs, hb⟩
      intro hf
      apply he
      rw [congrArg GlobalKeyCache.enabled hk]
      exact hf

private theorem cs_outcomeSpec_congr_base {S : Singletons}
    {cacheKeys : Bool} {s s' : ParserState} {r : ScanOutcome ParserState}
    (hb : CsSawFrame s s')
    (h : CsOutcomeSpec S cacheKeys s' r) :
    CsOutcomeSpec S cacheKeys s r := by
  rcases hb with ⟨hdocB, hnB, hiB, hrefB, hcoB, hkckB, hsawB⟩
  cases r with
  | ok t =>
      rcases h with ⟨hinv, hdoc, hn, hco, hlo, hhi, href, hsaw, hkc⟩
      refine ⟨hinv, hdoc.trans hdocB, hn.trans hnB, hco.trans hcoB,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hiB]
        exact hlo
      · rw [← hnB]
        exact hhi
      · exact href.trans hrefB
      · intro hs
        exact hsaw (hsawB hs)
      · exact cs_keyCacheFrame_congr_base (S := S) hkckB hkc
  | error t e =>
      rcases h with ⟨hinv, hdoc, hn, hco, hi, hthread, hsaw, hkc⟩
      refine ⟨hinv, hdoc.trans hdocB, hn.trans hnB, hco.trans hcoB,
        ?_, ?_, ?_, ?_⟩
      · exact hi.trans hiB
      · cases e with
        | refused => exact hthread
        | pyError =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | noMemory =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | badTape =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | other err =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
      · intro hs
        exact hsaw (hsawB hs)
      · exact cs_keyCacheFrame_congr_base (S := S) hkckB hkc
  | outOfFuel t => exact h

private theorem cs_outcomeSpec_trans {S : Singletons}
    {cacheKeys : Bool} {s s' : ParserState} {r : ScanOutcome ParserState}
    (hdocB : s'.doc = s.doc) (hnB : s'.n = s.n) (hiB : s'.i = s.i)
    (hrefB : s'.refusal = s.refusal) (hcoB : s'.cacheOn = s.cacheOn)
    (hsawB : ParserSawHighMonotone s s')
    (hkcB : ParserKeyCacheFrameOrUpdate cacheKeys s s')
    (h : CsOutcomeSpec S cacheKeys s' r) :
    CsOutcomeSpec S cacheKeys s r := by
  cases r with
  | ok t =>
      rcases h with ⟨hinv, hdoc, hn, hco, hlo, hhi, href, hsaw, hkc⟩
      refine ⟨hinv, hdoc.trans hdocB, hn.trans hnB, hco.trans hcoB,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hiB]
        exact hlo
      · rw [← hnB]
        exact hhi
      · exact href.trans hrefB
      · intro hs
        exact hsaw (hsawB hs)
      · exact cs_keyCacheFrame_trans (S := S) hkcB hkc
  | error t e =>
      rcases h with ⟨hinv, hdoc, hn, hco, hi, hthread, hsaw, hkc⟩
      refine ⟨hinv, hdoc.trans hdocB, hn.trans hnB, hco.trans hcoB,
        ?_, ?_, ?_, ?_⟩
      · exact hi.trans hiB
      · cases e with
        | refused => exact hthread
        | pyError =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | noMemory =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | badTape =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | other err =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
      · intro hs
        exact hsaw (hsawB hs)
      · exact cs_keyCacheFrame_trans (S := S) hkcB hkc
  | outOfFuel t => exact h

private theorem cs_flatOutcomeSpec_congr_base {S : Singletons}
    {cacheKeys : Bool} {s s' : ParserState} {r : ScanOutcome ParserState}
    (hb : CsSawFrame s s')
    (h : CsFlatOutcomeSpec S cacheKeys s' r) :
    CsFlatOutcomeSpec S cacheKeys s r := by
  rcases hb with ⟨hdocB, hnB, hiB, hrefB, hcoB, hkckB, hsawB⟩
  cases r with
  | ok t =>
      rcases h with ⟨hinv, hdoc, hn, hco, hi, href, hsaw, hkc⟩
      refine ⟨hinv, hdoc.trans hdocB, hn.trans hnB, hco.trans hcoB,
        hi.trans hiB, href.trans hrefB, ?_, ?_⟩
      · intro hs
        exact hsaw (hsawB hs)
      · exact cs_keyCacheFrame_congr_base (S := S) hkckB hkc
  | error t e =>
      rcases h with ⟨hinv, hdoc, hn, hco, hi, hthread, hsaw, hkc⟩
      refine ⟨hinv, hdoc.trans hdocB, hn.trans hnB, hco.trans hcoB,
        hi.trans hiB, ?_, ?_, ?_⟩
      · cases e with
        | refused => exact hthread
        | pyError =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | noMemory =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | badTape =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
        | other err =>
            show t.refusal = s.refusal
            exact hthread.trans hrefB
      · intro hs
        exact hsaw (hsawB hs)
      · exact cs_keyCacheFrame_congr_base (S := S) hkckB hkc
  | outOfFuel t => exact h

private theorem cs_bodyNonchar_lt {bs : Bytes} {lo to k : Nat}
    (h : ModelFused.bodyNonchar bs lo to = some k) : k < to := by
  unfold ModelFused.bodyNonchar at h
  dsimp only at h
  split at h
  · rename_i hnc
    injection h with hk
    rw [← hk]
    have hb := (Zjson.ParserProof.StringBytes.twScanFrom_bounds
      (bs := ((bs.drop lo).take (to - lo)).toList.map UInt8.toNat)
      (base := 0) (found := false) (nc := 0)
      (by intro hf; cases hf)).1 hnc
    simp [Zjson.ParserProof.StringBytes.twBodyScan] at hb
    have hmin : (Zjson.ParserProof.StringBytes.twScanFrom
        (List.take (to - lo) (List.drop lo
          (List.map UInt8.toNat (ByteArray.toList bs)))) 0 false 0).nc <
        to - lo :=
      Nat.lt_of_lt_of_le hb (Nat.min_le_left _ _)
    have hncEq : (Zjson.ParserProof.StringBytes.twBodyScan
        (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat)).nc =
        (Zjson.ParserProof.StringBytes.twScanFrom
          (List.take (to - lo) (List.drop lo
            (List.map UInt8.toNat (ByteArray.toList bs)))) 0 false 0).nc := by
      simp [Zjson.ParserProof.StringBytes.twBodyScan, ByteString.toList_drop,
        ByteString.toList_take, List.map_take, List.map_drop]
    rw [hncEq]
    by_cases hle : lo ≤ to
    · omega
    · have hsub : to - lo = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle)
      omega
  · simp at h

private theorem cs_parserHex4Digits_bad_le {s : ParserState}
    {q base badReason reason off : Nat} (hq : q ≤ s.n) :
    ∀ (rem offset qpos cp : Nat),
      parserHex4Digits s q base badReason rem offset qpos cp =
        .bad reason off →
      qpos ≤ s.n → off ≤ s.n := by
  intro rem
  induction rem with
  | zero =>
      intro offset qpos cp h hqpos
      cases h
  | succ rem ih =>
      intro offset qpos cp h hqpos
      unfold parserHex4Digits at h
      dsimp only at h
      by_cases hge : base + offset ≥ s.n
      · simp only [if_pos hge] at h
        injection h with _ hoff
        rw [← hoff]
        exact hq
      · simp only [if_neg hge] at h
        cases hd : hexDigit (parserDocByte s (base + offset)) with
        | none =>
            simp only [hd] at h
            injection h with _ hoff
            rw [← hoff]
            exact hqpos
        | some v =>
            simp only [hd] at h
            exact ih (offset + 1) qpos (cp * 16 + v) h hqpos

private theorem cs_parserStagedUnicodeEscape_after {s : ParserState}
    {q qpos i1 hi reason off : Nat}
    (hq : q ≤ s.n) (hqpos : qpos ≤ s.n)
    (h : (let i2 := i1 + 5
          if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
            if 0xDC00 ≤ hi then
              Except.error (sinkReasonUnpairedSurrogate, qpos)
            else if i2 ≥ s.n then
              Except.error (sinkReasonUnexpectedEnd, q)
            else if parserDocByte s i2 ≠ 0x5C then
              Except.error (sinkReasonUnpairedSurrogate, qpos)
            else if i2 + 1 ≥ s.n then
              Except.error (sinkReasonUnexpectedEnd, q)
            else if parserDocByte s (i2 + 1) ≠ 0x75 then
              Except.error (sinkReasonUnpairedSurrogate, qpos)
            else
              let loResult : Except (Nat × Nat) Nat :=
                if i2 + 5 < s.n then
                  match parserHex4At s (i2 + 2) with
                  | some hx => Except.ok hx
                  | none => Except.error (sinkReasonUnpairedSurrogate, qpos)
                else
                  match parserHex4Digits s q i2 sinkReasonUnpairedSurrogate
                      4 2 qpos 0 with
                  | .ok lo => Except.ok lo
                  | .bad reason off => Except.error (reason, off)
              match loResult with
              | .error err => Except.error err
              | .ok lo =>
                  if lo < 0xDC00 ∨ lo > 0xDFFF then
                    Except.error (sinkReasonUnpairedSurrogate, qpos)
                  else
                    Except.ok (0x10000 +
                      ((hi - 0xD800) * 1024 + (lo - 0xDC00)), i2 + 6)
          else Except.ok (hi, i2)) = .error (reason, off)) :
    off ≤ s.n := by
  dsimp only at h
  by_cases hsur : 0xD800 ≤ hi ∧ hi ≤ 0xDFFF
  · rw [if_pos hsur] at h
    by_cases hdc : 0xDC00 ≤ hi
    · simp only [if_pos hdc] at h
      injection h with hpair
      injection hpair with _ hoff
      rw [← hoff]
      exact hqpos
    · rw [if_neg hdc] at h
      by_cases hge1 : i1 + 5 ≥ s.n
      · simp only [if_pos hge1] at h
        injection h with hpair
        injection hpair with _ hoff
        rw [← hoff]
        exact hq
      · rw [if_neg hge1] at h
        by_cases hne1 : parserDocByte s (i1 + 5) ≠ 0x5C
        · simp only [if_pos hne1] at h
          injection h with hpair
          injection hpair with _ hoff
          rw [← hoff]
          exact hqpos
        · rw [if_neg hne1] at h
          by_cases hge2 : (i1 + 5) + 1 ≥ s.n
          · simp only [if_pos hge2] at h
            injection h with hpair
            injection hpair with _ hoff
            rw [← hoff]
            exact hq
          · rw [if_neg hge2] at h
            by_cases hne2 : parserDocByte s ((i1 + 5) + 1) ≠ 0x75
            · simp only [if_pos hne2] at h
              injection h with hpair
              injection hpair with _ hoff
              rw [← hoff]
              exact hqpos
            · rw [if_neg hne2] at h
              by_cases hlow : (i1 + 5) + 5 < s.n
              · rw [if_pos hlow] at h
                cases hx : parserHex4At s ((i1 + 5) + 2) with
                | none =>
                    simp only [hx] at h
                    injection h with hpair
                    injection hpair with _ hoff
                    rw [← hoff]
                    exact hqpos
                | some lo =>
                    rw [hx] at h
                    dsimp only at h
                    by_cases hlr : lo < 0xDC00 ∨ lo > 0xDFFF
                    · simp only [if_pos hlr] at h
                      injection h with hpair
                      injection hpair with _ hoff
                      rw [← hoff]
                      exact hqpos
                    · rw [if_neg hlr] at h
                      simp at h
              · rw [if_neg hlow] at h
                cases hd : parserHex4Digits s q (i1 + 5)
                    sinkReasonUnpairedSurrogate 4 2 qpos 0 with
                | ok lo =>
                    rw [hd] at h
                    dsimp only at h
                    by_cases hlr : lo < 0xDC00 ∨ lo > 0xDFFF
                    · simp only [if_pos hlr] at h
                      injection h with hpair
                      injection hpair with _ hoff
                      rw [← hoff]
                      exact hqpos
                    · rw [if_neg hlr] at h
                      simp at h
                | bad reason2 off2 =>
                    rw [hd] at h
                    simp only at h
                    injection h with hpair
                    injection hpair with _ hoff
                    rw [← hoff]
                    exact cs_parserHex4Digits_bad_le (q := q)
                      (base := i1 + 5) (badReason := sinkReasonUnpairedSurrogate)
                      hq 4 2 qpos 0 hd hqpos
  · rw [if_neg hsur] at h
    simp at h

private theorem cs_parserStagedUnicodeEscape_error_le {s : ParserState}
    {q qpos i1 reason off : Nat}
    (h : parserStagedUnicodeEscape s q qpos i1 = .error (reason, off))
    (hq : q ≤ s.n) (hqpos : qpos ≤ s.n) : off ≤ s.n := by
  unfold parserStagedUnicodeEscape at h
  dsimp only at h
  by_cases hlt : i1 + 4 < s.n
  · rw [if_pos hlt] at h
    cases hx : parserHex4At s (i1 + 1) with
    | none =>
        simp only [hx] at h
        injection h with hpair
        injection hpair with _ hoff
        rw [← hoff]
        exact hqpos
    | some hxval =>
        rw [hx] at h
        exact cs_parserStagedUnicodeEscape_after hq hqpos (by simpa using h)
  · rw [if_neg hlt] at h
    cases hd : parserHex4Digits s q i1 sinkReasonBadEscape 4 1 qpos 0 with
    | ok cp =>
        rw [hd] at h
        exact cs_parserStagedUnicodeEscape_after hq hqpos (by simpa using h)
    | bad reason2 off2 =>
        rw [hd] at h
        simp only at h
        injection h with hpair
        injection hpair with _ hoff
        rw [← hoff]
        exact cs_parserHex4Digits_bad_le (q := q) (base := i1)
          (badReason := sinkReasonBadEscape) hq 4 1 qpos 0 hd hqpos

private theorem cs_stagedDecodeAux {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (q bodyStart close : Nat) (cacheKeys : Bool) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat),
      ParserInv S s → q = s.i → bodyStart ≤ close →
      s.i < close + 1 → close + 1 ≤ s.n → close - i < fuel →
      CsOutcomeSpec S cacheKeys s
        (stagedDecodeAux effects q bodyStart close fuel s i o maxchar
          rawHigh codes) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes hinv hq hbodyle hlo hhi hfuel
      simp only [stagedDecodeAux]
      exfalso
      omega
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes hinv hq hbodyle hlo hhi hfuel
      simp only [stagedDecodeAux]
      have hqle : q ≤ s.n := by rw [hq]; exact hinv.cursorBound
      by_cases hge : i ≥ close
      · simp only [if_pos hge]
        by_cases hrh : rawHigh = true
        · simp only [if_pos hrh]
          let s1 : ParserState := { s with sawHigh := true }
          have hinv1 : ParserInv S s1 :=
            parserInv_set_sawHigh (S := S) hinv
          have hbase : CsSawFrame s s1 :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          cases hnon : ModelFused.bodyNonchar s1.doc bodyStart close with
          | some k =>
              simp only [hnon]
              have hklt : k < close := cs_bodyNonchar_lt hnon
              have hkoff : k ≤ s1.n := by
                show k ≤ s.n
                omega
              exact cs_outcomeSpec_congr_base (s := s) (s' := s1) hbase
                (cs_parserFailOutcome (S := S) (cacheKeys := cacheKeys)
                  s1 hinv1 hkoff)
          | none =>
              simp only [hnon]
              exact cs_outcomeSpec_congr_base (s := s) (s' := s1) hbase
                (cs_stagedFinish (effects := effects) heff
                  (s := s1) (codes := codes) (o := o) (maxchar := maxchar)
                  (close := close) (cacheKeys := cacheKeys)
                  hinv1 (by simpa [s1] using hlo) (by simpa [s1] using hhi))
        · simp only [if_neg hrh]
          exact cs_stagedFinish (effects := effects) heff
            (s := s) (codes := codes) (o := o) (maxchar := maxchar)
            (close := close) (cacheKeys := cacheKeys) hinv hlo hhi
      · simp only [if_neg hge]
        have hilt : i < close := by omega
        have hile : i ≤ s.n := by omega
        by_cases hctrl : parserDocByte s i < 0x20
        · simp only [if_pos hctrl]
          exact cs_parserFailOutcome (S := S) (cacheKeys := cacheKeys)
            s hinv (by omega)
        · simp only [if_neg hctrl]
          by_cases hbs : parserDocByte s i ≠ 0x5C
          · simp only [if_pos hbs]
            by_cases hascii : parserDocByte s i < 0x80
            · simp only [if_pos hascii]
              have hfuel' : close - (i + 1) < fuel := by omega
              exact ih s (i + 1) (o + 1)
                (Nat.max maxchar (parserDocByte s i).toNat) rawHigh
                (codes ++ [(parserDocByte s i).toNat]) hinv hq hbodyle
                hlo hhi hfuel'
            · simp only [if_neg hascii]
              cases hu : ModelFused.utf8Step s.doc i close with
              | none =>
                  simp only [hu]
                  let sBad : ParserState := { s with sawHigh := true }
                  have hinvBad : ParserInv S sBad :=
                    parserInv_set_sawHigh (S := S) hinv
                  have hbase : CsSawFrame s sBad :=
                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
                  exact cs_outcomeSpec_congr_base (s := s) (s' := sBad) hbase
                    (cs_parserFailOutcome (S := S) (cacheKeys := cacheKeys)
                      sBad hinvBad (by show s.n ≤ sBad.n; exact Nat.le_refl s.n))
              | some pk =>
                  obtain ⟨cp, k⟩ := pk
                  simp only [hu]
                  have hk : k ≠ 0 := (ModelFused.utf8Step_forward hu).2.1
                  have hfuel' : close - (i + k) < fuel := by omega
                  exact ih s (i + k) (o + 1) (Nat.max maxchar cp) true
                    (codes ++ [cp]) hinv hq hbodyle hlo hhi hfuel'
          · simp only [if_neg hbs]
            try dsimp only
            by_cases hi1 : i + 1 ≥ s.n
            · simp only [if_pos hi1]
              exact cs_parserFailOutcome (S := S) (cacheKeys := cacheKeys)
                s hinv hqle
            · simp only [if_neg hi1]
              by_cases hue : parserDocByte s (i + 1) = 0x75
              · simp only [if_pos hue]
                cases hesc : parserStagedUnicodeEscape s q i (i + 1) with
                | error err =>
                    simp only [hesc]
                    obtain ⟨reason, off⟩ := err
                    have hoff := cs_parserStagedUnicodeEscape_error_le
                      hesc hqle hile
                    exact cs_parserFailOutcome (S := S) (cacheKeys := cacheKeys)
                      s hinv hoff
                | ok pc =>
                    obtain ⟨cp, next⟩ := pc
                    simp only [hesc]
                    by_cases hnc : IsNoncharacter cp = true
                    · simp only [if_pos hnc]
                      exact cs_parserFailOutcome (S := S) (cacheKeys := cacheKeys)
                        s hinv hile
                    · simp only [if_neg hnc]
                      have hnext := parserStagedUnicodeEscape_next hesc
                      have hfuel' : close - next < fuel := by omega
                      exact ih s next (o + 1) (Nat.max maxchar cp) rawHigh
                        (codes ++ [cp]) hinv hq hbodyle hlo hhi hfuel'
              · simp only [if_neg hue]
                try dsimp only
                generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt
                cases hcp_val : cpOpt with
                | none =>
                    simp only [hcp_val]
                    exact cs_parserFailOutcome (S := S) (cacheKeys := cacheKeys)
                      s hinv hile
                | some cp =>
                    simp only [hcp_val]
                    have hfuel' : close - (i + 1 + 1) < fuel := by omega
                    exact ih s (i + 1 + 1) (o + 1) (Nat.max maxchar cp)
                      rawHigh (codes ++ [cp]) hinv hq hbodyle hlo hhi hfuel'

private theorem cs_parseEscapedStagedSource {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {q bodyStart close : Nat} {cacheKeys : Bool}
    (hinv : ParserInv S s) (hq : q = s.i) (hbodyle : bodyStart ≤ close)
    (hlo : s.i < close + 1) (hhi : close + 1 ≤ s.n) :
    CsOutcomeSpec S cacheKeys s
      (parseEscapedStagedSource effects s q bodyStart close) := by
  unfold parseEscapedStagedSource
  dsimp only
  by_cases hsmall : close - bodyStart + 1 ≤ 64
  · simp only [if_pos hsmall]
    have hfuel : close - bodyStart < s.n + 1 := by omega
    exact cs_stagedDecodeAux (effects := effects) heff q bodyStart close
      cacheKeys (s.n + 1) s bodyStart 0 0 false [] hinv hq hbodyle
      hlo hhi hfuel
  · simp only [if_neg hsmall]
    cases hcb : codeBufSource effects.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len' scratch' mem' =>
        dsimp only
        have hA := heff.alloc_admissible
        have hcbi := codeBufSource_parserInv (S := S) (A := effects.A)
          hA (s := s) hinv hcb
        dsimp only at hcbi
        rcases hcbi with ⟨hinv1, -, -, -⟩
        let s1 : ParserState :=
          { s with mem := mem',
                   snk := { s.snk with base :=
                     { s.snk.base with scratch := scratch' } } }
        have hq1 : q = s1.i := hq
        have hfuel : close - bodyStart < s1.n + 1 := by
          show close - bodyStart < s.n + 1
          omega
        exact cs_stagedDecodeAux (effects := effects) heff q bodyStart close
          cacheKeys (s.n + 1) s1 bodyStart 0 0 false [] hinv1 hq1 hbodyle
          (by simpa [s1] using hlo) (by simpa [s1] using hhi) hfuel
    | fail mem' =>
        dsimp only
        have hm : mem' = s.mem := codeBufSource_fail_unchanged hcb
        subst mem'
        have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s s :=
          cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys) hinv rfl
        exact cs_error_nonrefused (S := S) (cacheKeys := cacheKeys)
          (s := s) (t := s) (e := ScanError.ofFail .noMemory)
          hinv rfl rfl rfl rfl rfl (by decide) (fun hs => hs) hkc
    | alignmentFault =>
        dsimp only
        have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s s :=
          cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys) hinv rfl
        exact cs_error_nonrefused (S := S) (cacheKeys := cacheKeys)
          (s := s) (t := s) (e := ScanError.ofFail .noMemory)
          hinv rfl rfl rfl rfl rfl (by decide) (fun hs => hs) hkc
    | overflow =>
        dsimp only
        have hkc : ParserKeyCacheFrameOrUpdate cacheKeys s s :=
          cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys) hinv rfl
        exact cs_error_nonrefused (S := S) (cacheKeys := cacheKeys)
          (s := s) (t := s) (e := ScanError.ofFail .noMemory)
          hinv rfl rfl rfl rfl rfl (by decide) (fun hs => hs) hkc

private theorem cs_parserFailOutcome_flat {S : Singletons} {cacheKeys : Bool}
    (s : ParserState) (hinv : ParserInv S s) {reason offset : Nat}
    (hoff : offset ≤ s.n) :
    CsFlatOutcomeSpec S cacheKeys s
      (parserFailOutcome s reason offset) := by
  unfold parserFailOutcome
  exact cs_parserFailSource s hinv hoff (cacheKeys := cacheKeys)

private theorem cs_parseStringHighSource {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bodyStart close : Nat} {cacheKeys : Bool}
    (hinv : ParserInv S s) (hclose : close ≤ s.n) :
    CsFlatOutcomeSpec S cacheKeys s
      (parseStringHighSource effects s bodyStart close cacheKeys) := by
  unfold parseStringHighSource
  dsimp only
  let s1 : ParserState := { s with sawHigh := true }
  have hinv1 : ParserInv S s1 := parserInv_set_sawHigh (S := S) hinv
  have hbase : CsSawFrame s s1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have hclose1 : close ≤ s1.n := by simpa [s1] using hclose
  refine cs_flatOutcomeSpec_congr_base (s := s) (s' := s1) hbase ?_
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      have hoff : s1.n ≤ s1.n := Nat.le_refl _
      exact cs_parserFailOutcome_flat (S := S) (cacheKeys := cacheKeys)
        s1 hinv1 hoff
  | some cs =>
      dsimp only
      cases hnon : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          have hklt : k < close := cs_bodyNonchar_lt hnon
          exact cs_parserFailOutcome_flat (S := S) (cacheKeys := cacheKeys)
            s1 hinv1 (by show k ≤ s1.n; omega)
      | none =>
          dsimp only
          let body := parserBodyBytes s1 bodyStart close
          let nchars := cs.length
          let maxchar := parserMaxCodePoint cs
          cases hnew : effects.newUnicodeKnown s1 body nchars maxchar with
          | error f =>
              dsimp only
              cases hpb : effects.pushBuilt s1 (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      have hshape := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (f := f) (r := .error f2) hinv1 hpb
                      rcases hshape with
                        ⟨hno, hInv2, hstk2, hrt2, hfrm2, hHeap2, hOwn2⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := s1) (s' := s2) (built := .error f)
                        (r := .error f2) hinv1 (cs_pushBuilt_pre_err (S := S)) hpb
                      rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                        hsaw2, hco2, hk2⟩
                      have he : ScanError.ofFail f2 = .noMemory := by
                        rw [hno]; rfl
                      have hne : ScanError.ofFail f2 ≠ .refused := by
                        rw [he]; decide
                      refine ⟨hInv2b, hdoc2, hn2, hco2, hi2, ?_, ?_, ?_⟩
                      · exact ParserRefusalThread.of_error hne href2
                      · intro hs
                        rw [hsaw2]
                      · exact cs_keyCacheFrame_of_eq hInv2b hk2
                  | ok u =>
                      cases u
                      dsimp only
                      have hshape := pushBuilt_errorBuilt_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := s2)
                        (f := f) (r := .ok ()) hinv1 hpb
                      rcases hshape with
                        ⟨hInv2, hstk2, hrt2, hfrm2, hslot2, hHeap2, hOwn2⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := s1) (s' := s2) (built := .error f)
                        (r := .ok ()) hinv1 (cs_pushBuilt_pre_err (S := S)) hpb
                      rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                        hsaw2, hco2, hk2⟩
                      refine ⟨hInv2b, hdoc2, hn2, hco2, hi2, href2, ?_, ?_⟩
                      · intro hs
                        rw [hsaw2]
                      · exact cs_keyCacheFrame_of_eq hInv2b hk2
          | ok pair =>
              obtain ⟨sC, obj⟩ := pair
              dsimp only
              obtain ⟨hInvC, hdocC, hnC, hcoC, hiC, hrefC, hsawC,
                hkC, hpendC, hheapC⟩ :=
                cs_newUnicodeKnown_full (effects := effects) heff
                  (s := s1) (s' := sC) (bytes := body) (nchars := nchars)
                  (maxchar := maxchar) (o := obj) hinv1 hnew
              obtain ⟨hInvC2, hsrC2, hpreC2, hfreshC2⟩ :=
                newUnicodeKnown_ok_facts (effects := effects) heff
                  (s := s1) (s' := sC) hinv1 hnew
              cases hpb : effects.pushBuilt sC (.ok obj) with
              | mk sP res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      have hshape := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := sC) (s' := sP)
                        (o := obj) (r := .error f2) hInvC hpreC2 hpb
                      rcases hshape with
                        ⟨hno, hInvP, hstkP, hrtP, hfrmP, hHeapP, hOwnP⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := sC) (s' := sP) (built := .ok obj)
                        (r := .error f2) hInvC (cs_pushBuilt_pre_ok (S := S) hpreC2) hpb
                      rcases hfr with ⟨hInvPb, hdocP, hnP, hiP, hrefP,
                        hsawP, hcoP, hkP⟩
                      have he : ScanError.ofFail f2 = .noMemory := by
                        rw [hno]; rfl
                      have hne : ScanError.ofFail f2 ≠ .refused := by
                        rw [he]; decide
                      have hkPK : sP.keyCache = s1.keyCache := by
                        exact hkP.trans hkC
                      refine ⟨hInvPb, hdocP.trans hdocC, hnP.trans hnC,
                        hcoP.trans hcoC, hiP.trans hiC, ?_, ?_, ?_⟩
                      · exact ParserRefusalThread.of_error hne
                          (hrefP.trans hrefC)
                      · intro hs
                        rw [hsawP, hsawC]
                      · exact cs_keyCacheFrame_of_eq hInvPb hkPK
                  | ok u =>
                      cases u
                      dsimp only
                      have hshape := pushBuilt_ok_shape (S := S)
                        (effects := effects) heff (s := sC) (s' := sP)
                        (o := obj) (r := .ok ()) hInvC hpreC2 hpb
                      rcases hshape with
                        ⟨hInvP, hstkP, hrtP, hfrmP, hrootP, herrP,
                          hheapP, hownP⟩
                      have hfr := cs_pushBuilt_frame (effects := effects) heff
                        (s := sC) (s' := sP) (built := .ok obj)
                        (r := .ok ()) hInvC (cs_pushBuilt_pre_ok (S := S) hpreC2) hpb
                      rcases hfr with ⟨hInvPb, hdocP, hnP, hiP, hrefP,
                        hsawP, hcoP, hkP⟩
                      have hkPK : sP.keyCache = s1.keyCache := by
                        exact hkP.trans hkC
                      by_cases hck : cacheKeys = true
                      · rw [if_pos hck]
                        by_cases hgate :
                            (decide (close - bodyStart ≤ keyCacheMaxKey) &&
                              parserCacheUsable sP) = true
                        · rw [if_pos hgate]
                          have hliveP : sP.snk.base.refs.inv.heap.live obj = true :=
                            parserInv_rootSlot_live (S := S) hInvP hrootP
                          obtain ⟨hInvR, hdocR, hnR, hiR, hrefR, hsawR,
                            hcoR, hkR, hstkR, hrtR, hfrmR, herrR,
                            hHeapR, hOwnR⟩ :=
                            cs_rememberKey_full (effects := effects) heff
                              (s := sP) (bytes := body) (len := close - bodyStart)
                              (obj := obj) hInvP hliveP
                          have hkRK : (effects.rememberKey sP body
                              (close - bodyStart) obj).keyCache = s1.keyCache :=
                            hkR.trans hkPK
                          refine ⟨hInvR, by rw [hdocR, hdocP, hdocC],
                            by rw [hnR, hnP, hnC], by rw [hcoR, hcoP, hcoC],
                            by rw [hiR, hiP, hiC], by rw [hrefR, hrefP, hrefC],
                            ?_, ?_⟩
                          · intro hs
                            rw [hsawR, hsawP, hsawC]
                          · exact cs_keyCacheFrame_of_eq hInvR hkRK
                        · rw [if_neg hgate]
                          refine ⟨hInvPb, hdocP.trans hdocC, hnP.trans hnC,
                            hcoP.trans hcoC, hiP.trans hiC, hrefP.trans hrefC,
                            ?_, ?_⟩
                          · intro hs
                            rw [hsawP, hsawC]
                          · exact cs_keyCacheFrame_of_eq hInvPb hkPK
                      · rw [if_neg hck]
                        refine ⟨hInvPb, hdocP.trans hdocC, hnP.trans hnC,
                          hcoP.trans hcoC, hiP.trans hiC, hrefP.trans hrefC,
                          ?_, ?_⟩
                        · intro hs
                          rw [hsawP, hsawC]
                        · exact cs_keyCacheFrame_of_eq hInvPb hkPK

private theorem HeapObjPres.live {s t : ParserState} (h : HeapObjPres s t)
    {o : ObjId} (hl : s.snk.base.refs.inv.heap.live o = true) :
    t.snk.base.refs.inv.heap.live o = true := by
  unfold Heap.live at hl ⊢
  cases hx : s.snk.base.refs.inv.heap.lookup o with
  | none => simp [hx] at hl
  | some c =>
      rcases h o c hx with ⟨c', h', _⟩
      simp [h']

private theorem cs_ok_set_i {S : Singletons} {cacheKeys : Bool}
    {s t : ParserState} (hinv : ParserInv S t)
    (hdoc : t.doc = s.doc) (hn : t.n = s.n) (hco : t.cacheOn = s.cacheOn)
    (href : t.refusal = s.refusal) (hsaw : ParserSawHighMonotone s t)
    (hkc : ParserKeyCacheFrameOrUpdate cacheKeys s t)
    {i' : Nat} (hlo : s.i < i') (hhi : i' ≤ t.n) :
    CsOkSpec S cacheKeys s { t with i := i' } := by
  have hinvT : ParserInv S { t with i := i' } :=
    parserInv_set_i (S := S) hinv hhi
  refine ⟨hinvT, hdoc, hn, hco, hlo, ?_, href, hsaw, hkc⟩
  show i' ≤ s.n
  rw [← hn]
  exact hhi

private theorem cs_parseStringPlainConstruct {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {cacheable cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (hinv : ParserInv S s) (hlenBody : len ≤ body.length)
    (hlo : s.i < close + 1) (hhi : close + 1 ≤ s.n) :
    CsOutcomeSpec S cacheKeys s
      (parseStringPlainConstruct effects s cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainConstruct
  dsimp only
  cases high with
  | true =>
      cases hs : parseStringHighSource effects s bodyStart close cacheKeys with
      | ok t =>
          dsimp only
          have hflat := cs_parseStringHighSource (effects := effects) heff
            (s := s) (bodyStart := bodyStart) (close := close)
            (cacheKeys := cacheKeys) hinv (by omega)
          rw [hs] at hflat
          rcases hflat with ⟨hinvT, hdocT, hnT, hcoT, hiT, hrefT, hsawT,
            hkcT⟩
          have hhiT : close + 1 ≤ t.n := by rw [hnT]; exact hhi
          exact cs_ok_set_i (S := S) (cacheKeys := cacheKeys)
            (s := s) (t := t) (i' := close + 1)
            hinvT hdocT hnT hcoT hrefT hsawT hkcT hlo hhiT
      | error t e =>
          dsimp only
          have hflat := cs_parseStringHighSource (effects := effects) heff
            (s := s) (bodyStart := bodyStart) (close := close)
            (cacheKeys := cacheKeys) hinv (by omega)
          rw [hs] at hflat
          exact hflat
      | outOfFuel t =>
          dsimp only
          have hflat := cs_parseStringHighSource (effects := effects) heff
            (s := s) (bodyStart := bodyStart) (close := close)
            (cacheKeys := cacheKeys) hinv (by omega)
          rw [hs] at hflat
          exact hflat
  | false =>
      cases hnew : effects.newAscii s body with
      | error f =>
          dsimp only
          have hf : f = .pyError := heff.newAscii_err hinv hnew
          cases hpb : effects.pushBuilt s (.error f) with
          | mk s2 res =>
              cases res with
              | error f2 =>
                  dsimp only
                  have hshape := pushBuilt_errorBuilt_shape (S := S)
                    (effects := effects) heff (s := s) (s' := s2)
                    (f := f) (r := .error f2) hinv hpb
                  rcases hshape with
                    ⟨hno, hInv2, hstk2, hrt2, hfrm2, hHeap2, hOwn2⟩
                  have hfr := cs_pushBuilt_frame (effects := effects) heff
                    (s := s) (s' := s2) (built := .error f)
                    (r := .error f2) hinv (cs_pushBuilt_pre_err (S := S)) hpb
                  rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                    hsaw2, hco2, hk2⟩
                  have he : ScanError.ofFail f2 = .noMemory := by
                    rw [hno]; rfl
                  have hne : ScanError.ofFail f2 ≠ .refused := by
                    rw [he]; decide
                  refine ⟨hInv2b, hdoc2, hn2, hco2, hi2, ?_, ?_, ?_⟩
                  · exact ParserRefusalThread.of_error hne href2
                  · intro hs
                    rw [hsaw2]
                    exact hs
                  · exact cs_keyCacheFrame_of_eq hInv2b hk2
              | ok u =>
                  cases u
                  dsimp only
                  have hshape := pushBuilt_errorBuilt_shape (S := S)
                    (effects := effects) heff (s := s) (s' := s2)
                    (f := f) (r := .ok ()) hinv hpb
                  rcases hshape with
                    ⟨hInv2, hstk2, hrt2, hfrm2, hslot2, hHeap2, hOwn2⟩
                  have hfr := cs_pushBuilt_frame (effects := effects) heff
                    (s := s) (s' := s2) (built := .error f)
                    (r := .ok ()) hinv (cs_pushBuilt_pre_err (S := S)) hpb
                  rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                    hsaw2, hco2, hk2⟩
                  have hhi2 : close + 1 ≤ s2.n := by rw [hn2]; exact hhi
                  refine cs_ok_set_i (S := S) (cacheKeys := cacheKeys)
                    (s := s) (t := s2) (i' := close + 1)
                    hInv2b hdoc2 hn2 hco2 href2 ?_ ?_ hlo hhi2
                  · intro hs
                    rw [hsaw2]
                    exact hs
                  · exact cs_keyCacheFrame_of_eq hInv2b hk2
      | ok pair =>
          obtain ⟨s1, obj⟩ := pair
          dsimp only
          obtain ⟨hInv1, hdoc1, hn1, hco1, hi1, href1, hsaw1, hk1,
            hpend1, hheap1⟩ :=
            cs_newAscii_full (effects := effects) heff (s := s) (s' := s1)
              (bytes := body) (o := obj) hinv hnew
          obtain ⟨hInv1b, hsr1, hpre1, hfresh1⟩ :=
            newAscii_ok_facts (effects := effects) heff (s := s)
              (s' := s1) (bytes := body) (o := obj) hinv hnew
          cases hpb : effects.pushBuilt s1 (.ok obj) with
          | mk s2 res =>
              cases res with
              | error f2 =>
                  dsimp only
                  have hshape := pushBuilt_ok_shape (S := S)
                    (effects := effects) heff (s := s1) (s' := s2)
                    (o := obj) (r := .error f2) hInv1 hpre1 hpb
                  rcases hshape with
                    ⟨hno, hInv2, hstk2, hrt2, hfrm2, hHeap2, hOwn2⟩
                  have hfr := cs_pushBuilt_frame (effects := effects) heff
                    (s := s1) (s' := s2) (built := .ok obj)
                    (r := .error f2) hInv1 (cs_pushBuilt_pre_ok (S := S) hpre1) hpb
                  rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                    hsaw2, hco2, hk2⟩
                  have he : ScanError.ofFail f2 = .noMemory := by
                    rw [hno]; rfl
                  have hne : ScanError.ofFail f2 ≠ .refused := by
                    rw [he]; decide
                  have hk2s : s2.keyCache = s.keyCache := hk2.trans hk1
                  refine ⟨hInv2b, hdoc2.trans hdoc1, hn2.trans hn1,
                    hco2.trans hco1, hi2.trans hi1, ?_, ?_, ?_⟩
                  · exact ParserRefusalThread.of_error hne
                      (href2.trans href1)
                  · intro hs
                    rw [hsaw2, hsaw1]
                    exact hs
                  · exact cs_keyCacheFrame_of_eq hInv2b hk2s
              | ok u =>
                  cases u
                  dsimp only
                  have hshape := pushBuilt_ok_shape (S := S)
                    (effects := effects) heff (s := s1) (s' := s2)
                    (o := obj) (r := .ok ()) hInv1 hpre1 hpb
                  rcases hshape with
                    ⟨hInv2, hstk2, hrt2, hfrm2, hroot2, herr2,
                      hheap2, hown2⟩
                  have hfr := cs_pushBuilt_frame (effects := effects) heff
                    (s := s1) (s' := s2) (built := .ok obj)
                    (r := .ok ()) hInv1 (cs_pushBuilt_pre_ok (S := S) hpre1) hpb
                  rcases hfr with ⟨hInv2b, hdoc2, hn2, hi2, href2,
                    hsaw2, hco2, hk2⟩
                  have hk2s : s2.keyCache = s.keyCache := hk2.trans hk1
                  have hlive2 : s2.snk.base.refs.inv.heap.live obj = true :=
                    parserInv_rootSlot_live (S := S) hInv2b hroot2
                  cases cacheKeys with
                  | false =>
                      have hdocS := hdoc2.trans hdoc1
                      have hnS := hn2.trans hn1
                      have hcoS := hco2.trans hco1
                      have hrefS := href2.trans href1
                      have hhi2 : close + 1 ≤ s2.n := by rw [hnS]; exact hhi
                      refine cs_ok_set_i (S := S) (cacheKeys := false)
                        (s := s) (t := s2) (i' := close + 1)
                        hInv2b hdocS hnS hcoS hrefS ?_ ?_ hlo hhi2
                      · intro hs
                        rw [hsaw2, hsaw1]
                        exact hs
                      · exact cs_keyCacheFrame_of_eq hInv2b hk2s
                  | true =>
                      have hdocS := hdoc2.trans hdoc1
                      have hnS := hn2.trans hn1
                      have hcoS := hco2.trans hco1
                      have hrefS := href2.trans href1
                      have hsawS : ParserSawHighMonotone s s2 := by
                        intro hs
                        rw [hsaw2, hsaw1]
                        exact hs
                      have hkc2 : ParserKeyCacheFrameOrUpdate true s s2 :=
                        cs_keyCacheFrame_of_eq hInv2b hk2s
                      by_cases hcache : cacheable = true
                      · rw [if_pos hcache]
                        let s3a := effects.rememberKey s2 body len obj
                        have hrk := cs_rememberKey_full (effects := effects) heff
                          (s := s2) (bytes := body) (len := len) (obj := obj)
                          hInv2b hlive2
                        dsimp only at hrk
                        rcases hrk with
                          ⟨hInv3a, hdoc3a, hn3a, hi3a, href3a, hsaw3a,
                            hco3a, hk3a, hstk3a, hrt3a, hfrm3a, herr3a,
                            hHeap3a, hOwn3a⟩
                        have hlive3a : s3a.snk.base.refs.inv.heap.live obj = true :=
                          HeapObjPres.live hHeap3a hlive2
                        have hnoterr3a : obj ∉ s3a.snk.base.refs.inv.errRefs := by
                          rw [herr3a]
                          exact herr2
                        have hdoc3 := hdoc3a.trans hdocS
                        have hn3 := hn3a.trans hnS
                        have hco3 := hco3a.trans hcoS
                        have hi3 := hi3a.trans hi2
                        have href3 := href3a.trans hrefS
                        have hsaw3 : ParserSawHighMonotone s s3a := by
                          intro hs
                          rw [hsaw3a]
                          exact hsawS hs
                        have hk3s : s3a.keyCache = s.keyCache :=
                          hk3a.trans hk2s
                        by_cases hlenMax : len ≤ keyCacheMaxLen
                        · rw [if_pos hlenMax]
                          have hcs := cs_cacheStore_full (effects := effects) heff
                            (s := s3a) (bytes := body) (len := len)
                            (obj := obj) hInv3a hlenBody hlive3a hnoterr3a
                          dsimp only at hcs
                          rcases hcs with
                            ⟨hInv4, hdoc4, hn4, hi4, href4, hsaw4, hco4,
                              hen4, hmiss4, htorn4, hslen4, htlen4,
                              hstk4, hrt4, hfrm4, hHeap4⟩
                          have hdoc4s := hdoc4.trans hdoc3
                          have hn4s := hn4.trans hn3
                          have hco4s := hco4.trans hco3
                          have href4s := href4.trans href3
                          have hhi4 : close + 1 ≤
                              (effects.cacheStore s3a body len obj).n := by
                            rw [hn4s]; exact hhi
                          have hsaw4s : ParserSawHighMonotone s
                              (effects.cacheStore s3a body len obj) := by
                            intro hs
                            rw [hsaw4]
                            exact hsaw3 hs
                          have hkc4 : ParserKeyCacheFrameOrUpdate true s
                              (effects.cacheStore s3a body len obj) := by
                            refine ⟨?_, ?_, hslen4, htlen4⟩
                            · exact htorn4.trans
                                (congrArg GlobalKeyCache.tornDown hk3s)
                            · intro hf
                              rw [hen4]
                              rw [congrArg GlobalKeyCache.enabled hk3s]
                              exact hf
                          exact cs_ok_set_i (S := S) (cacheKeys := true)
                            (s := s) (t := effects.cacheStore s3a body len obj)
                            (i' := close + 1)
                            hInv4 hdoc4s hn4s hco4s href4s hsaw4s hkc4
                            hlo hhi4
                        · rw [if_neg hlenMax]
                          have hhi3 : close + 1 ≤ s3a.n := by rw [hn3]; exact hhi
                          have hkc3 : ParserKeyCacheFrameOrUpdate true s s3a :=
                            cs_keyCacheFrame_of_eq hInv3a hk3s
                          exact cs_ok_set_i (S := S) (cacheKeys := true)
                            (s := s) (t := s3a) (i' := close + 1)
                            hInv3a hdoc3 hn3 hco3 href3 hsaw3 hkc3 hlo hhi3
                      · rw [if_neg hcache]
                        simp only [Bool.false_eq_true, if_false, if_true]
                        by_cases hlenMax : len ≤ keyCacheMaxLen
                        · rw [if_pos hlenMax]
                          have hcs := cs_cacheStore_full (effects := effects) heff
                            (s := s2) (bytes := body) (len := len) (obj := obj)
                            hInv2b hlenBody hlive2 herr2
                          dsimp only at hcs
                          rcases hcs with
                            ⟨hInv4, hdoc4, hn4, hi4, href4, hsaw4, hco4,
                              hen4, hmiss4, htorn4, hslen4, htlen4,
                              hstk4, hrt4, hfrm4, hHeap4⟩
                          have hdoc4s := hdoc4.trans hdocS
                          have hn4s := hn4.trans hnS
                          have hco4s := hco4.trans hcoS
                          have href4s := href4.trans hrefS
                          have hhi4 : close + 1 ≤
                              (effects.cacheStore s2 body len obj).n := by
                            rw [hn4s]; exact hhi
                          have hsaw4s : ParserSawHighMonotone s
                              (effects.cacheStore s2 body len obj) := by
                            intro hs
                            rw [hsaw4]
                            exact hsawS hs
                          have hkc4 : ParserKeyCacheFrameOrUpdate true s
                              (effects.cacheStore s2 body len obj) := by
                            refine ⟨?_, ?_, hslen4, htlen4⟩
                            · exact htorn4.trans
                                (congrArg GlobalKeyCache.tornDown hk2s)
                            · intro hf
                              rw [hen4]
                              rw [congrArg GlobalKeyCache.enabled hk2s]
                              exact hf
                          simpa [CsOutcomeSpec]
                            using cs_ok_set_i (S := S) (cacheKeys := true)
                              (s := s) (t := effects.cacheStore s2 body len obj)
                              (i' := close + 1)
                              hInv4 hdoc4s hn4s hco4s href4s hsaw4s hkc4
                              hlo hhi4
                        · rw [if_neg hlenMax]
                          have hhi2 : close + 1 ≤ s2.n := by rw [hnS]; exact hhi
                          simpa [CsOutcomeSpec]
                            using cs_ok_set_i (S := S) (cacheKeys := true)
                              (s := s) (t := s2) (i' := close + 1)
                              hInv2b hdocS hnS hcoS hrefS hsawS hkc2 hlo hhi2

private theorem cs_parseStringPlainAfterFind {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s1 : ParserState} {cacheable cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (hinv1 : ParserInv S s1) (hlenBody : len ≤ body.length)
    (hlo : s1.i < close + 1) (hhi : close + 1 ≤ s1.n) :
    CsOutcomeSpec S cacheKeys s1
      (parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
        bodyStart len body) := by
  unfold parseStringPlainAfterFind
  dsimp only
  by_cases hgate :
      (cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true
  · simp only [if_pos hgate]
    have hckT : cacheKeys = true := by
      cases cacheKeys <;> simp_all
    subst cacheKeys
    cases hkl : effects.cacheLookup s1 body len with
    | mk opt s2 =>
        dsimp only
        have hcl := cs_cacheLookup_full (effects := effects) heff
          (s := s1) (bytes := body) (len := len) hinv1 hlenBody
        dsimp only at hcl
        rw [hkl] at hcl
        dsimp only at hcl
        rcases hcl with
          ⟨hInv2, hdoc2, hn2, hi2, href2, hsaw2, hco2, hsnk2, hmem2,
            hsingle2, htable2, hids2, htorn2, hen2, hmemKey2, hheap2⟩
        have hkc12 : ParserKeyCacheFrameOrUpdate true s1 s2 :=
          ⟨htorn2, hen2, hInv2.keyCacheValid.single_len,
            hInv2.keyCacheValid.table_len⟩
        have hsaw12 : ParserSawHighMonotone s1 s2 := by
          intro hs
          rw [hsaw2]
          exact hs
        have hlo2 : s2.i < close + 1 := by rw [hi2]; exact hlo
        have hhi2 : close + 1 ≤ s2.n := by rw [hn2]; exact hhi
        cases opt with
        | none =>
            have hcons := cs_parseStringPlainConstruct (effects := effects)
              heff (s := s2) (cacheable := cacheable) (cacheKeys := true)
              (high := high) (close := close) (bodyStart := bodyStart)
              (len := len) (body := body) hInv2 hlenBody hlo2 hhi2
            exact cs_outcomeSpec_trans (S := S) (cacheKeys := true)
              (s := s1) (s' := s2) (r := _)
              hdoc2 hn2 hi2 href2 hco2 hsaw12 hkc12 hcons
        | some key =>
            have hliveOld : s1.snk.base.refs.inv.heap.live key = true :=
              hinv1.keyCacheValid.live key (hmemKey2 key rfl)
            have hliveKey : s2.snk.base.refs.inv.heap.live key = true := by
              rw [hsnk2]
              exact hliveOld
            cases hpc : effects.pushCached s2 key with
            | mk sP res =>
                cases res with
                | error f =>
                    simp only [hpc]
                    have hsh := pushCached_shape (S := S)
                      (effects := effects) heff (s := s2) (s' := sP)
                      (obj := key) (res := .error f) hInv2 hliveKey hpc
                    rcases hsh with ⟨hno, hsPeq, hfrmP, hheapP⟩
                    have he : ScanError.ofFail f = .noMemory := by
                      rw [hno]; rfl
                    have hne : ScanError.ofFail f ≠ .refused := by
                      rw [he]; decide
                    have hinner : CsOutcomeSpec S true s2
                        (.error sP (ScanError.ofFail f)) := by
                      rw [hsPeq]
                      have hkcSelf : ParserKeyCacheFrameOrUpdate true s2 s2 :=
                        cs_keyCacheFrame_of_eq hInv2 rfl
                      exact cs_error_nonrefused (S := S) (cacheKeys := true)
                        (s := s2) (t := s2) (e := ScanError.ofFail f)
                        hInv2 rfl rfl rfl rfl rfl hne (fun hs => hs) hkcSelf
                    exact cs_outcomeSpec_trans (S := S) (cacheKeys := true)
                      (s := s1) (s' := s2) (r := _)
                      hdoc2 hn2 hi2 href2 hco2 hsaw12 hkc12 hinner
                | ok u =>
                    cases u
                    simp only [hpc]
                    have hsh := pushCached_shape (S := S)
                      (effects := effects) heff (s := s2) (s' := sP)
                      (obj := key) (res := .ok ()) hInv2 hliveKey hpc
                    rcases hsh with
                      ⟨hInvP, hstkP, hrtP, hfrmP, hrootP, hheapP⟩
                    have hfrP := cs_pushCached_frame (effects := effects) heff
                      (s := s2) (s' := sP) (obj := key) (res := .ok ())
                      hInv2 hliveKey hpc
                    rcases hfrP with ⟨hInvPb, hfrmPb, hdocP, hnP, hiP,
                      hrefP, hsawP, hcoP, hkP⟩
                    have hsaw2P : ParserSawHighMonotone s2 sP := by
                      intro hs
                      rw [hsawP]
                      exact hs
                    have hhiP : close + 1 ≤ sP.n := by rw [hnP]; exact hhi2
                    have hloP : s2.i < close + 1 := hlo2
                    by_cases hcache : cacheable = true
                    · rw [if_pos hcache]
                      have hliveP : sP.snk.base.refs.inv.heap.live key = true :=
                        parserInv_rootSlot_live (S := S) hInvP hrootP
                      obtain ⟨hInvR, hdocR, hnR, hiR, hrefR, hsawR,
                        hcoR, hkR, hstkR, hrtR, hfrmR, herrR,
                        hHeapR, hOwnR⟩ :=
                        cs_rememberKey_full (effects := effects) heff
                          (s := sP) (bytes := body) (len := len) (obj := key)
                          hInvP hliveP
                      have hdocRs : (effects.rememberKey sP body len key).doc =
                          s2.doc := hdocR.trans hdocP
                      have hnRs : (effects.rememberKey sP body len key).n =
                          s2.n := hnR.trans hnP
                      have hcoRs :
                          (effects.rememberKey sP body len key).cacheOn =
                            s2.cacheOn := hcoR.trans hcoP
                      have hrefRs :
                          (effects.rememberKey sP body len key).refusal =
                            s2.refusal := hrefR.trans hrefP
                      have hsawRs : ParserSawHighMonotone s2
                          (effects.rememberKey sP body len key) := by
                        intro hs
                        rw [hsawR]
                        exact hsaw2P hs
                      have hkRs :
                          (effects.rememberKey sP body len key).keyCache =
                            sP.keyCache := hkR
                      have hkPs : sP.keyCache = s2.keyCache := hkP
                      have hkc2R : ParserKeyCacheFrameOrUpdate true s2
                          (effects.rememberKey sP body len key) := by
                        exact cs_keyCacheFrame_of_eq hInvR
                          (hkRs.trans hkPs)
                      have hhiR : close + 1 ≤
                          (effects.rememberKey sP body len key).n := by
                        rw [hnRs]; exact hhi2
                      exact cs_outcomeSpec_trans (S := S) (cacheKeys := true)
                        (s := s1) (s' := s2) (r := _)
                        hdoc2 hn2 hi2 href2 hco2 hsaw12 hkc12
                        (cs_ok_set_i (S := S) (cacheKeys := true)
                          (s := s2)
                          (t := effects.rememberKey sP body len key)
                          (i' := close + 1)
                          hInvR hdocRs hnRs hcoRs hrefRs hsawRs hkc2R
                          hloP hhiR)
                    · rw [if_neg hcache]
                      have hkPs : sP.keyCache = s2.keyCache := hkP
                      have hkc2P : ParserKeyCacheFrameOrUpdate true s2 sP :=
                        cs_keyCacheFrame_of_eq hInvPb hkPs
                      exact cs_outcomeSpec_trans (S := S) (cacheKeys := true)
                        (s := s1) (s' := s2) (r := _)
                        hdoc2 hn2 hi2 href2 hco2 hsaw12 hkc12
                        (cs_ok_set_i (S := S) (cacheKeys := true)
                          (s := s2) (t := sP) (i' := close + 1)
                          hInvPb hdocP hnP hcoP hrefP hsaw2P hkc2P
                          hloP hhiP)
  · simp only [if_neg hgate]
    exact cs_parseStringPlainConstruct (effects := effects) heff
      (s := s1) (cacheable := cacheable) (cacheKeys := cacheKeys)
      (high := high) (close := close) (bodyStart := bodyStart)
      (len := len) (body := body) hinv1 hlenBody hlo hhi

private theorem cs_parseStringPlainSource {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s0 : ParserState} {cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (hinv0 : ParserInv S s0) (hlenBody : len ≤ body.length)
    (hlo : s0.i < close + 1) (hhi : close + 1 ≤ s0.n) :
    CsOutcomeSpec S cacheKeys s0
      (parseStringPlainSource effects s0 cacheKeys high close bodyStart len
        body) := by
  unfold parseStringPlainSource
  dsimp only
  by_cases hck : cacheKeys = true
  · simp only [if_pos hck]
    by_cases husable :
        (decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0) = true
    · rw [if_pos husable]
      cases hfk : FusedFindKeyDenotes s0.snk.base body len with
      | mk opt bstate =>
          try dsimp only
          generalize hs1 :
              ({ s0 with snk := { s0.snk with base := bstate } } : ParserState) = s1
          have hfkSnd : bstate =
              (FusedFindKeyDenotes s0.snk.base body len).2 :=
            (congrArg Prod.snd hfk).symm
          have hfkFst : opt =
              (FusedFindKeyDenotes s0.snk.base body len).1 :=
            (congrArg Prod.fst hfk).symm
          have hsEq : s1 =
              { s0 with snk := { s0.snk with base :=
                (FusedFindKeyDenotes s0.snk.base body len).2 } } := by
            rw [← hs1]
            exact congrArg (fun b => ({ s0 with snk :=
              { s0.snk with base := b } } : ParserState)) hfkSnd
          have hf := fusedFindKey_parserInv (S := S) (s := s0)
            hinv0 body len
          dsimp only at hf
          rcases hf with ⟨hinv1Exp, hsr1Exp, hliveExp⟩
          have hinv1 : ParserInv S s1 := by
            simpa [hsEq] using hinv1Exp
          have hliveOpt : ∀ key : ObjId, opt = some key ->
              s1.snk.base.refs.inv.heap.live key = true := by
            intro key hkey
            have hkey' :
                (FusedFindKeyDenotes s0.snk.base body len).1 = some key := by
              rw [← hfkFst]
              exact hkey
            have hl := hliveExp key hkey'
            simpa [hsEq] using hl
          have hdoc10 : s1.doc = s0.doc := by rw [hsEq]
          have hn10 : s1.n = s0.n := by rw [hsEq]
          have hi10 : s1.i = s0.i := by rw [hsEq]
          have href10 : s1.refusal = s0.refusal := by rw [hsEq]
          have hco10 : s1.cacheOn = s0.cacheOn := by rw [hsEq]
          have hsaw10 : ParserSawHighMonotone s0 s1 := by
            intro hs
            rw [hsEq]
            exact hs
          have hk10 : s1.keyCache = s0.keyCache := by rw [hsEq]
          have hk01 : ParserKeyCacheFrameOrUpdate cacheKeys s0 s1 :=
            cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys) hinv1 hk10
          have hlo1 : s1.i < close + 1 := by rw [hi10]; exact hlo
          have hhi1 : close + 1 ≤ s1.n := by rw [hn10]; exact hhi
          cases opt with
          | some key =>
              try dsimp only
              cases hpc : effects.pushCached s1 key with
              | mk sP res =>
                  cases res with
                  | error f =>
                      try dsimp only
                      have hliveKey : s1.snk.base.refs.inv.heap.live key = true :=
                        hliveOpt key rfl
                      have hsh := pushCached_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := sP)
                        (obj := key) (res := .error f) hinv1 hliveKey hpc
                      rcases hsh with ⟨hno, hsPeq, hfrmP, hheapP⟩
                      have he : ScanError.ofFail f = .noMemory := by
                        rw [hno]; rfl
                      have hne : ScanError.ofFail f ≠ .refused := by
                        rw [he]; decide
                      have hinner : CsOutcomeSpec S cacheKeys s1
                          (.error sP (ScanError.ofFail f)) := by
                        rw [hsPeq]
                        have hkcSelf :
                            ParserKeyCacheFrameOrUpdate cacheKeys s1 s1 :=
                          cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys)
                            hinv1 rfl
                        exact cs_error_nonrefused (S := S)
                          (cacheKeys := cacheKeys) (s := s1) (t := s1)
                          (e := ScanError.ofFail f)
                          hinv1 rfl rfl rfl rfl rfl hne (fun hs => hs) hkcSelf
                      exact cs_outcomeSpec_trans (S := S)
                        (cacheKeys := cacheKeys) (s := s0) (s' := s1)
                        hdoc10 hn10 hi10 href10 hco10 hsaw10 hk01 hinner
                  | ok u =>
                      cases u
                      try dsimp only
                      have hliveKey : s1.snk.base.refs.inv.heap.live key = true :=
                        hliveOpt key rfl
                      have hsh := pushCached_shape (S := S)
                        (effects := effects) heff (s := s1) (s' := sP)
                        (obj := key) (res := .ok ()) hinv1 hliveKey hpc
                      rcases hsh with
                        ⟨hInvP, hstkP, hrtP, hfrmP, hrootP, hheapP⟩
                      have hfrP := cs_pushCached_frame (effects := effects) heff
                        (s := s1) (s' := sP) (obj := key) (res := .ok ())
                        hinv1 hliveKey hpc
                      rcases hfrP with ⟨hInvPb, hfrmPb, hdocP, hnP, hiP,
                        hrefP, hsawP, hcoP, hkP⟩
                      have hsaw1P : ParserSawHighMonotone s1 sP := by
                        intro hs
                        rw [hsawP]
                        exact hs
                      have hkc1P :
                          ParserKeyCacheFrameOrUpdate cacheKeys s1 sP :=
                        cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys)
                          hInvPb hkP
                      have hhiP : close + 1 ≤ sP.n := by rw [hnP]; exact hhi1
                      have hinner : CsOutcomeSpec S cacheKeys s1
                          (.ok { sP with i := close + 1 }) :=
                        cs_ok_set_i (S := S) (cacheKeys := cacheKeys)
                          (s := s1) (t := sP) (i' := close + 1)
                          hInvPb hdocP hnP hcoP hrefP hsaw1P hkc1P hlo1 hhiP
                      exact cs_outcomeSpec_trans (S := S)
                        (cacheKeys := cacheKeys) (s := s0) (s' := s1)
                        hdoc10 hn10 hi10 href10 hco10 hsaw10 hk01 hinner
          | none =>
              try dsimp only
              have hcons := cs_parseStringPlainAfterFind (effects := effects)
                heff (s1 := s1) (cacheable :=
                  decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
                (cacheKeys := cacheKeys) (high := high)
                (close := close) (bodyStart := bodyStart) (len := len)
                (body := body) hinv1 hlenBody hlo1 hhi1
              exact cs_outcomeSpec_trans (S := S)
                (cacheKeys := cacheKeys) (s := s0) (s' := s1)
                hdoc10 hn10 hi10 href10 hco10 hsaw10 hk01 hcons
    · rw [if_neg husable]
      exact cs_parseStringPlainAfterFind (effects := effects) heff
        (s1 := s0) (cacheable :=
          decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0)
        (cacheKeys := cacheKeys) (high := high)
        (close := close) (bodyStart := bodyStart) (len := len)
        (body := body) hinv0 hlenBody hlo hhi
  · have hcond :
        ¬((if cacheKeys = true then
              decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
            else false) = true) := by
      simp [hck]
    rw [if_neg hcond]
    exact cs_parseStringPlainAfterFind (effects := effects) heff
      (s1 := s0) (cacheable :=
        if cacheKeys = true then
          decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0
        else false)
      (cacheKeys := cacheKeys) (high := high)
      (close := close) (bodyStart := bodyStart)
      (len := len) (body := body) hinv0 hlenBody hlo hhi

private def CsScanSpec (S : Singletons) (s : ParserState) (q : Nat) :
    ParserStringScan → Prop
  | .done t close _special _high => t = s ∧ q + 1 ≤ close ∧ close < s.n
  | .accepted t =>
      ParserInv S t ∧ t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
      s.i < t.i ∧ t.i ≤ s.n ∧ t.refusal = s.refusal ∧
      ParserSawHighMonotone s t ∧ t.keyCache = s.keyCache
  | .error t e =>
      ParserInv S t ∧ t.doc = s.doc ∧ t.n = s.n ∧ t.cacheOn = s.cacheOn ∧
      t.i = s.i ∧ ParserRefusalThread s (.error t e) ∧
      ParserSawHighMonotone s t ∧ t.keyCache = s.keyCache

private theorem cs_parserFailSource_scan {S : Singletons} {q : Nat}
    (s : ParserState) (hinv : ParserInv S s) {reason offset : Nat}
    (hoff : offset ≤ s.n) :
    CsScanSpec S s q (ParserStringScan.error
      (parserFailSource s reason offset).1 .refused) := by
  have h := cs_parserFailSource (S := S) (cacheKeys := false)
    (reason := reason) (offset := offset) s hinv hoff
  rcases h with ⟨hinvT, hdoc, hn, hco, hi, hthread, hsaw, hkc⟩
  exact ⟨hinvT, hdoc, hn, hco, hi, hthread, hsaw, hkc⟩

private theorem cs_parserTailScan {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      ParserInv S s → q = s.i → q + 1 ≤ j →
      CsScanSpec S s q
        (parserTailScan effects q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hinv hq hqi
      simp only [parserTailScan]
      have hoff : q ≤ s.n := by rw [hq]; exact hinv.cursorBound
      exact cs_parserFailSource_scan s hinv hoff
  | succ fuel ih =>
      intro s j special high hinv hq hqi
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge]
        have hoff : q ≤ s.n := by rw [hq]; exact hinv.cursorBound
        exact cs_parserFailSource_scan s hinv hoff
      · simp only [if_neg hge]
        have hjlt : j < s.n := by omega
        by_cases hqj : parserDocByte s j = 0x22
        · simp only [if_pos hqj]
          exact ⟨rfl, hqi, hjlt⟩
        · simp only [if_neg hqj]
          by_cases hbs : parserDocByte s j = 0x5C
          · simp only [if_pos hbs]
            have hf := cs_fastEscapedSource (effects := effects) heff s q
              hinv hq
            cases hfe : fastEscapedSource effects s q with
            | accepted t =>
                simp only [hfe]
                rw [hfe] at hf
                exact hf
            | failed t e =>
                simp only [hfe]
                rw [hfe] at hf
                exact hf
            | declined t =>
                simp only [hfe]
                rw [hfe] at hf
                exact ih s (j + 2) true high hinv hq (by omega)
          · simp only [if_neg hbs]
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20))
              (high || decide (0x80 ≤ (parserDocByte s j).toNat))
              hinv hq (by omega)

private theorem cs_parserBlockScan {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      ParserInv S s → q = s.i → q + 1 ≤ i →
      CsScanSpec S s q
        (parserBlockScan effects q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hinv hq hqi
      simp only [parserBlockScan]
      exact cs_parserTailScan (effects := effects) heff q (s.n + 1) s i
        special hvHigh hinv hq hqi
  | succ fuel ih =>
      intro s i special hvHigh hinv hq hqi
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            simp only [hfs]
            exact ih s (i + 32) special hvHigh' hinv hq (by omega)
        | some k =>
            simp only [hfs]
            have hklt : k < block.length := parserFirstSpecial?_lt hfs
            have hk32 : k < 32 := by simpa [block] using hklt
            have hiat : i + k < s.n := by omega
            have hgeAt : q + 1 ≤ i + k := by omega
            by_cases hqj : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hqj]
              exact ⟨rfl, hgeAt, hiat⟩
            · simp only [if_neg hqj]
              by_cases hbs : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hbs]
                have hf := cs_fastEscapedSource (effects := effects) heff s q
                  hinv hq
                cases hfe : fastEscapedSource effects s q with
                | accepted t =>
                    simp only [hfe]
                    rw [hfe] at hf
                    exact hf
                | failed t e =>
                    simp only [hfe]
                    rw [hfe] at hf
                    exact hf
                | declined t =>
                    simp only [hfe]
                    rw [hfe] at hf
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close =>
                        simp only [hclose]
                        have hbnd := findClose_bounds_local hclose
                        have hclosen : close < s.n := by
                          have hdoc := hinv.docShape
                          omega
                        exact ⟨rfl, hbnd.1, hclosen⟩
                    | none =>
                        simp only [hclose]
                        have hoff : q ≤ s.n := by rw [hq]; exact hinv.cursorBound
                        exact cs_parserFailSource_scan s hinv hoff
              · simp only [if_neg hbs]
                cases hclose : ModelFused.findClose s.doc q with
                | some close =>
                    simp only [hclose]
                    have hbnd := findClose_bounds_local hclose
                    have hclosen : close < s.n := by
                      have hdoc := hinv.docShape
                      omega
                    exact ⟨rfl, hbnd.1, hclosen⟩
                | none =>
                    simp only [hclose]
                    have hoff : q ≤ s.n := by rw [hq]; exact hinv.cursorBound
                    exact cs_parserFailSource_scan s hinv hoff
      · simp only [if_neg hfit]
        exact cs_parserTailScan (effects := effects) heff q (s.n + 1) s i
          special hvHigh hinv hq hqi

private theorem cs_parserStringScanSource {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    (s : ParserState) (q : Nat) (hinv : ParserInv S s) (hq : q = s.i) :
    CsScanSpec S s q (parserStringScanSource effects s q) := by
  unfold parserStringScanSource
  exact cs_parserBlockScan (effects := effects) heff q (s.n + 1) s
    (q + 1) false false hinv hq (by omega)

private theorem cs_callSpec_of_outcome {S : Singletons} {cacheKeys : Bool}
    {s : ParserState} {r : ScanOutcome ParserState}
    (hinv : ParserInv S s) (h : CsOutcomeSpec S cacheKeys s r) :
    ParseStringCallSpec S s cacheKeys r := by
  cases r with
  | ok t =>
      rcases h with ⟨hinvT, hdoc, hn, hco, hlo, hhi, href, hsaw, hkc⟩
      refine ⟨?_, ?_, ?_, ?_, hsaw, hkc,
        ⟨hinvT.dom, hinvT.dom.valid.1.1⟩⟩
      · refine ⟨hdoc, hn, hco, Nat.le_of_lt hlo, hhi, hinvT, ?_, hsaw⟩
        exact ParserRefusalThread.of_ok href
      · intro t' ht'
        injection ht' with hEq
        subst t'
        exact ⟨hlo, hhi⟩
      · intro t' e ht'
        cases ht'
      · intro t' ht'
        injection ht' with hEq
        subst t'
        exact href
  | error t e =>
      rcases h with ⟨hinvT, hdoc, hn, hco, hi, hthread, hsaw, hkc⟩
      refine ⟨?_, ?_, ?_, ?_, hsaw, hkc,
        ⟨hinvT.dom, hinvT.dom.valid.1.1⟩⟩
      · refine ⟨hdoc, hn, hco, ?_, ?_, hinvT, hthread, hsaw⟩
        · change s.i ≤ t.i
          rw [hi]
          exact Nat.le_refl _
        · change t.i ≤ s.n
          rw [hi]
          exact hinv.cursorBound
      · intro t' ht'
        cases ht'
      · intro t' e' ht'
        injection ht' with hEq he
        subst t'
        subst e'
        exact hi
      · intro t' ht'
        cases ht'
  | outOfFuel t =>
      cases h

/-- String call contract of the full source `Parser.parseString` model. -/
theorem parseStringSource_contract {S : Singletons} {A : AllocOp} {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} (hinv : ParserInv S s) (cacheKeys : Bool)
    (r : ScanOutcome ParserState)
    (h : parseStringSource effects s cacheKeys = r) :
    ParseStringCallSpec S s cacheKeys r := by
  subst r
  unfold parseStringSource
  dsimp only
  have hscan := cs_parserStringScanSource (effects := effects) heff
    s s.i hinv rfl
  cases hs : parserStringScanSource effects s s.i with
  | accepted s' =>
      simp only [hs] at hscan ⊢
      rcases hscan with ⟨hinvT, hdoc, hn, hco, hlo, hhi, href, hsaw, hk⟩
      exact cs_callSpec_of_outcome (S := S) (cacheKeys := cacheKeys) hinv
        ⟨hinvT, hdoc, hn, hco, hlo, hhi, href, hsaw,
          cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys) hinvT hk⟩
  | error s' e =>
      simp only [hs] at hscan ⊢
      rcases hscan with ⟨hinvT, hdoc, hn, hco, hi, hthread, hsaw, hk⟩
      exact cs_callSpec_of_outcome (S := S) (cacheKeys := cacheKeys) hinv
        ⟨hinvT, hdoc, hn, hco, hi, hthread, hsaw,
          cs_keyCacheFrame_of_eq (cacheKeys := cacheKeys) hinvT hk⟩
  | done s0 close special high =>
      simp only [hs] at hscan ⊢
      rcases hscan with ⟨hs0, hclose1, hclose2⟩
      subst s0
      by_cases hspec : ¬ special
      · rw [if_pos hspec]
        have hclosele : close ≤ s.n := by omega
        have hstart : s.i + 1 ≤ close := hclose1
        have hbodyLen := parserBodyBytes_length_local (s := s)
          (bodyStart := s.i + 1) (close := close) hinv.docShape hstart hclosele
        have hlenBody : close - (s.i + 1) ≤
            (parserBodyBytes s (s.i + 1) close).length := by
          rw [hbodyLen]
          exact Nat.le_refl _
        have hlo : s.i < close + 1 := by omega
        have hhi : close + 1 ≤ s.n := by omega
        have hplain := cs_parseStringPlainSource (effects := effects) heff
          (s0 := s) (cacheKeys := cacheKeys) (high := high)
          (close := close) (bodyStart := s.i + 1)
          (len := close - (s.i + 1))
          (body := parserBodyBytes s (s.i + 1) close)
          hinv hlenBody hlo hhi
        exact cs_callSpec_of_outcome (S := S) (cacheKeys := cacheKeys)
          hinv hplain
      · rw [if_neg hspec]
        have hlo : s.i < close + 1 := by omega
        have hhi : close + 1 ≤ s.n := by omega
        have hstg := cs_parseEscapedStagedSource (effects := effects) heff
          (s := s) (q := s.i) (bodyStart := s.i + 1) (close := close)
          (cacheKeys := cacheKeys) hinv rfl hclose1 hlo hhi
        exact cs_callSpec_of_outcome (S := S) (cacheKeys := cacheKeys)
          hinv hstg

/-! ## String denotation helpers -/

private theorem sd_bodyNonchar_of_literal_none {bs : Bytes} {lo to : Nat}
    {l : List UInt8}
    (hslice : ((bs.drop lo).take (to - lo)).toList = l) :
    ModelFused.bodyNonchar (ByteString.literal l) 0 l.length = none →
    ModelFused.bodyNonchar bs lo to = none := by
  intro h
  rw [ModelFused.bodyNonchar_eq_none_iff] at h ⊢
  have hlitSlice : ((ByteString.literal l).drop 0).take (l.length - 0) =
      ByteString.literal l := by
    rw [ByteString.drop_zero, Nat.sub_zero]
    apply ByteString.eq_of_toList_eq
    simp [ByteString.toList_take, ByteString.toList_literal]
  have hdoc : (((bs.drop lo).take (to - lo)).toList.map UInt8.toNat) =
      l.map UInt8.toNat := by rw [hslice]
  have hlit : (((ByteString.literal l).drop 0).take (l.length - 0)).toList.map
      UInt8.toNat = l.map UInt8.toNat := by
    rw [hlitSlice, ByteString.toList_literal]
  rw [hdoc, ← hlit]
  exact h

private theorem sd_parserBodyBytes_slice_eq (s : ParserState)
    (bodyStart close : Nat) :
    (s.doc.drop bodyStart).take (close - bodyStart) =
      ByteString.literal (parserBodyBytes s bodyStart close) := by
  apply ByteString.eq_of_toList_eq
  simp [parserBodyBytes, ByteString.toList_take, ByteString.toList_drop,
    ByteString.toList_literal]

private theorem sd_parserDocByte_getElem? {s : ParserState} {i : Nat}
    (hdoc : s.n = s.doc.size) (hi : i < s.n) :
    s.doc[i]? = some (parserDocByte s i) := by
  have hlen : i < s.doc.length := by
    rw [ByteString.length_eq_size]
    omega
  unfold parserDocByte
  rw [ByteString.getElem?_eq_getElem hlen]
  simp

private theorem sd_decodeBody_parserBodyBytes_ascii {s : ParserState}
    {bodyStart close : Nat}
    (hdoc : s.n = s.doc.size) (hclose : close ≤ s.n)
    (hasc : ∀ b ∈ parserBodyBytes s bodyStart close, b.toNat ≤ 0x7F) :
    ModelFused.decodeBody s.doc bodyStart close =
      some ((parserBodyBytes s bodyStart close).map
        (fun b => b.toNat)) := by
  let body := parserBodyBytes s bodyStart close
  have hdocLen : close ≤ s.doc.length := by
    rw [ByteString.length_eq_size]
    omega
  have hdec := parserKeyBytesCodePoints?_ascii body hasc
  unfold parserKeyBytesCodePoints? at hdec
  have hto : body.length ≤ (ByteString.literal body).length := by
    simp [ByteString.length_eq_size, ByteString.size_literal]
  have hreadsLit : Utf8Reads (ByteString.literal body)
      (body.map (fun b => b.toNat)) := by
    have hreads := (ModelFused.decodeBody_spec_fixed (ByteString.literal body)
      0 body.length (body.map (fun b => b.toNat)) hto).1 hdec
    have hlit : ((ByteString.literal body).drop 0).take body.length =
        ByteString.literal body := by
      rw [ByteString.drop_zero]
      apply ByteString.eq_of_toList_eq
      simp [ByteString.toList_take, ByteString.toList_literal]
    rw [Nat.sub_zero, hlit] at hreads
    exact hreads
  have hslice : (s.doc.drop bodyStart).take (close - bodyStart) =
      ByteString.literal body := sd_parserBodyBytes_slice_eq s bodyStart close
  have hreadsDoc : Utf8Reads ((s.doc.drop bodyStart).take (close - bodyStart))
      (body.map (fun b => b.toNat)) := by
    rw [hslice]
    exact hreadsLit
  exact (ModelFused.decodeBody_spec_fixed s.doc bodyStart close
    (body.map (fun b => b.toNat)) hdocLen).2 hreadsDoc

private theorem sd_bodyNonchar_parserBodyBytes_ascii {s : ParserState}
    {bodyStart close : Nat}
    (hasc : ∀ b ∈ parserBodyBytes s bodyStart close, b.toNat ≤ 0x7F) :
    ModelFused.bodyNonchar s.doc bodyStart close = none := by
  exact sd_bodyNonchar_of_literal_none
    (bs := s.doc) (lo := bodyStart) (to := close)
    (l := parserBodyBytes s bodyStart close) rfl
    (bodyNonchar_literal_none_of_ascii _ hasc)

private theorem sd_mem_parserBodyBytes_getElem? {s : ParserState}
    {bodyStart close : Nat} {x : UInt8}
    (hx : x ∈ parserBodyBytes s bodyStart close) :
    ∃ j, bodyStart ≤ j ∧ j < close ∧ s.doc[j]? = some x := by
  unfold parserBodyBytes at hx
  rw [ByteString.toList_take, ByteString.toList_drop] at hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨k, hk, hxget⟩
  have hlenTake : (List.take (close - bodyStart)
      (List.drop bodyStart (ByteArray.toList s.doc))).length =
      min (close - bodyStart)
        (List.drop bodyStart (ByteArray.toList s.doc)).length := by
    rw [List.length_take]
  have hklt : k < close - bodyStart := by
    have hk' := hk
    rw [hlenTake] at hk'
    omega
  have htakeng : (List.take (close - bodyStart)
      (List.drop bodyStart (ByteArray.toList s.doc)))[k]? = some x := by
    rw [List.getElem?_eq_getElem hk, hxget]
  have hdropng : (List.drop bodyStart (ByteArray.toList s.doc))[k]? =
      some x := by
    rwa [List.getElem?_take_of_lt hklt] at htakeng
  have hdoclist : (ByteArray.toList s.doc)[bodyStart + k]? = some x := by
    rw [List.getElem?_drop] at hdropng
    simpa [Nat.add_comm] using hdropng
  have hdocget : s.doc[bodyStart + k]? = some x := by
    rwa [ByteString.toList_getElem?_eq_getElem?] at hdoclist
  exact ⟨bodyStart + k, by omega, by omega, hdocget⟩

private theorem sd_bodyNonchar_none_of_docByte_lt80 {s : ParserState}
    {bodyStart close : Nat} (hdoc : s.n = s.doc.size)
    (h : ∀ j, bodyStart ≤ j → j < close →
      (parserDocByte s j).toNat < 0x80) :
    ModelFused.bodyNonchar s.doc bodyStart close = none := by
  apply sd_bodyNonchar_of_literal_none
    (bs := s.doc) (lo := bodyStart) (to := close)
    (l := parserBodyBytes s bodyStart close) rfl
  apply bodyNonchar_literal_none_of_ascii
  intro x hx
  obtain ⟨j, hjlo, hjhi, hdocget⟩ :=
    sd_mem_parserBodyBytes_getElem? (s := s) (bodyStart := bodyStart)
      (close := close) (x := x) hx
  have hltn : j < s.n := by
    have hlt := (ByteString.getElem?_eq_some_iff.mp hdocget).1
    rw [ByteString.length_eq_size] at hlt
    omega
  have hdb := sd_parserDocByte_getElem? hdoc hltn
  have hxj : x = parserDocByte s j := by
    rw [hdb] at hdocget
    injection hdocget with h
    exact h.symm
  rw [hxj]
  have hb := h j hjlo hjhi
  omega

private theorem sd_parserFailOutcome_matches_model {s : ParserState}
    {r : ModelFused.RefusalReason} {off : Nat} (hoff : off ≤ s.n) :
    parserFailOutcome s (sinkReasonOfModel r) off =
      .error { s with refusal := parserRefusalOfModel s ⟨r, off⟩ } .refused := by
  unfold parserFailOutcome parserFailSource parserRefusalOfModel
  simp [Nat.min_eq_left hoff]

private theorem sd_parserHex4At_eq_Hex4 {s : ParserState} {idx : Nat}
    (hdoc : s.n = s.doc.size) (hvalid : idx + 3 < s.n) :
    parserHex4At s idx =
      Hex4 (parserDocByte s idx) (parserDocByte s (idx + 1))
        (parserDocByte s (idx + 2)) (parserDocByte s (idx + 3)) := by
  have hb0 := sd_parserDocByte_getElem? (s := s) (i := idx) hdoc (by omega)
  have hb1 := sd_parserDocByte_getElem? (s := s) (i := idx + 1) hdoc (by omega)
  have hb2 := sd_parserDocByte_getElem? (s := s) (i := idx + 2) hdoc (by omega)
  have hb3 := sd_parserDocByte_getElem? (s := s) (i := idx + 3) hdoc (by omega)
  unfold parserHex4At Hex4
  rw [hb0, hb1, hb2, hb3]
  dsimp only
  simp only [hexDigit_eq_HexVal]
  cases hv0 : HexVal (parserDocByte s idx) with
  | none => rfl
  | some d0 =>
      cases hv1 : HexVal (parserDocByte s (idx + 1)) with
      | none => rfl
      | some d1 =>
          cases hv2 : HexVal (parserDocByte s (idx + 2)) with
          | none => rfl
          | some d2 =>
              cases hv3 : HexVal (parserDocByte s (idx + 3)) with
              | none => rfl
              | some d3 =>
                  dsimp only
                  congr 1
                  exact hex4_value_eq

private theorem sd_hex4At_bad_of_Hex4_none {bs : Bytes} {q qpos : Nat}
    {h0 h1 h2 h3 : UInt8}
    (hb0 : bs[qpos + 2]? = some h0) (hb1 : bs[qpos + 3]? = some h1)
    (hb2 : bs[qpos + 4]? = some h2) (hb3 : bs[qpos + 5]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = none) :
    ModelFused.hex4At bs q qpos 4 0 (qpos + 2) =
      .bad ⟨.badEscape, qpos⟩ := by
  unfold Hex4 at hx
  rw [show (4 : Nat) = 3 + 1 from rfl, ModelFused.hex4At_step, hb0]
  dsimp only
  rw [hexDigit_eq_HexVal h0]
  cases hv0 : HexVal h0 with
  | none => rfl
  | some v0 =>
      dsimp only
      rw [show (3 : Nat) = 2 + 1 from rfl, ModelFused.hex4At_step, hb1]
      dsimp only
      rw [hexDigit_eq_HexVal h1]
      cases hv1 : HexVal h1 with
      | none => rfl
      | some v1 =>
          dsimp only
          rw [show (2 : Nat) = 1 + 1 from rfl, ModelFused.hex4At_step, hb2]
          dsimp only
          rw [hexDigit_eq_HexVal h2]
          cases hv2 : HexVal h2 with
          | none => rfl
          | some v2 =>
              dsimp only
              rw [show (1 : Nat) = 0 + 1 from rfl, ModelFused.hex4At_step, hb3]
              dsimp only
              rw [hexDigit_eq_HexVal h3]
              cases hv3 : HexVal h3 with
              | none => rfl
              | some v3 =>
                  exfalso
                  simp [hv0, hv1, hv2, hv3] at hx

private theorem sd_hex4LowAt_bad_of_Hex4_none {bs : Bytes} {q qpos : Nat}
    {h0 h1 h2 h3 : UInt8}
    (hb0 : bs[qpos + 8]? = some h0) (hb1 : bs[qpos + 9]? = some h1)
    (hb2 : bs[qpos + 10]? = some h2) (hb3 : bs[qpos + 11]? = some h3)
    (hx : Hex4 h0 h1 h2 h3 = none) :
    ModelFused.hex4LowAt bs q qpos 4 0 (qpos + 8) =
      .bad ⟨.unpairedSurrogate, qpos⟩ := by
  unfold Hex4 at hx
  rw [show (4 : Nat) = 3 + 1 from rfl, ModelFused.hex4LowAt_step, hb0]
  dsimp only
  rw [hexDigit_eq_HexVal h0]
  cases hv0 : HexVal h0 with
  | none => rfl
  | some v0 =>
      dsimp only
      rw [show (3 : Nat) = 2 + 1 from rfl, ModelFused.hex4LowAt_step, hb1]
      dsimp only
      rw [hexDigit_eq_HexVal h1]
      cases hv1 : HexVal h1 with
      | none => rfl
      | some v1 =>
          dsimp only
          rw [show (2 : Nat) = 1 + 1 from rfl, ModelFused.hex4LowAt_step, hb2]
          dsimp only
          rw [hexDigit_eq_HexVal h2]
          cases hv2 : HexVal h2 with
          | none => rfl
          | some v2 =>
              dsimp only
              rw [show (1 : Nat) = 0 + 1 from rfl, ModelFused.hex4LowAt_step, hb3]
              dsimp only
              rw [hexDigit_eq_HexVal h3]
              cases hv3 : HexVal h3 with
              | none => rfl
              | some v3 =>
                  exfalso
                  simp [hv0, hv1, hv2, hv3] at hx

private def sd_hexStepMatches (next : Nat) (res : ParserHexResult)
    (step : ModelFused.Step (Nat × Nat)) : Prop :=
  match res, step with
  | .ok cp, .done p => p = (cp, next)
  | .bad reason off, .bad rr =>
      sinkReasonOfModel rr.reason = reason ∧ rr.offset = off
  | _, _ => False

private def sd_hex4Loop (bs : Bytes) (q qpos : Nat)
    (badR : ModelFused.RefusalReason) (next : Nat) :
    Nat → Nat → Nat → ModelFused.Step (Nat × Nat)
  | 0, cp, _ => .done (cp, next)
  | k + 1, cp, idx =>
      match bs[idx]? with
      | some b =>
          match hexDigit b with
          | some v => sd_hex4Loop bs q qpos badR next k (cp * 16 + v) (idx + 1)
          | none => .bad ⟨badR, qpos⟩
      | none => .bad ⟨ModelFused.RefusalReason.unexpectedEnd, q⟩

private theorem sd_hex4Loop_eq_hex4At (bs : Bytes) (q qpos : Nat)
    {badR : ModelFused.RefusalReason} {next : Nat}
    (hbad : badR = .badEscape) (hnext : next = qpos + 6) :
    ∀ (k cp idx : Nat),
      sd_hex4Loop bs q qpos badR next k cp idx =
        ModelFused.hex4At bs q qpos k cp idx := by
  intro k
  induction k with
  | zero =>
      intro cp idx
      change ModelFused.Step.done (cp, next) =
        ModelFused.Step.done (cp, qpos + 6)
      rw [hnext]
  | succ k ih =>
      intro cp idx
      rw [ModelFused.hex4At_step]
      unfold sd_hex4Loop
      cases hb : bs[idx]? with
      | none => simp [hb]
      | some b =>
          cases hv : hexDigit b with
          | none => simp [hb, hv, hbad]
          | some v => simp [hb, hv]; exact ih (cp * 16 + v) (idx + 1)

private theorem sd_hex4Loop_eq_hex4LowAt (bs : Bytes) (q qpos : Nat)
    {badR : ModelFused.RefusalReason} {next : Nat}
    (hbad : badR = .unpairedSurrogate) (hnext : next = qpos + 12) :
    ∀ (k cp idx : Nat),
      sd_hex4Loop bs q qpos badR next k cp idx =
        ModelFused.hex4LowAt bs q qpos k cp idx := by
  intro k
  induction k with
  | zero =>
      intro cp idx
      change ModelFused.Step.done (cp, next) =
        ModelFused.Step.done (cp, qpos + 12)
      rw [hnext]
  | succ k ih =>
      intro cp idx
      rw [ModelFused.hex4LowAt_step]
      unfold sd_hex4Loop
      cases hb : bs[idx]? with
      | none => simp [hb]
      | some b =>
          cases hv : hexDigit b with
          | none => simp [hb, hv, hbad]
          | some v => simp [hb, hv]; exact ih (cp * 16 + v) (idx + 1)

private theorem sd_parserHex4Digits_matches {s : ParserState}
    {hdoc : s.n = s.doc.size} (q : Nat) :
    ∀ (base badReason rem offset qpos cp : Nat)
      (r : ModelFused.RefusalReason) (next : Nat),
      badReason = sinkReasonOfModel r →
      sd_hexStepMatches next
        (parserHex4Digits s q base badReason rem offset qpos cp)
        (sd_hex4Loop s.doc q qpos r next rem cp (base + offset)) := by
  intro base badReason rem
  induction rem with
  | zero =>
      intro offset qpos cp r next hbad
      simp [sd_hexStepMatches, parserHex4Digits, sd_hex4Loop]
  | succ rem ih =>
      intro offset qpos cp r next hbad
      unfold parserHex4Digits sd_hex4Loop
      dsimp only
      by_cases hge : base + offset ≥ s.n
      · have hnone : s.doc[base + offset]? = none := by
          cases hget : s.doc[base + offset]? with
          | none => rfl
          | some b =>
              have hlt := (ByteString.getElem?_eq_some_iff.mp hget).1
              rw [ByteString.length_eq_size] at hlt
              have hsn : base + offset < s.n := by omega
              omega
        simp [sd_hexStepMatches, sinkReasonOfModel, hge, hnone]
      · have hltn : base + offset < s.n := by omega
        have hdocbyte : s.doc[base + offset]? =
            some (parserDocByte s (base + offset)) :=
          sd_parserDocByte_getElem? hdoc hltn
        rw [if_neg hge, hdocbyte]
        cases hv : hexDigit (parserDocByte s (base + offset)) with
        | none => simp [sd_hexStepMatches, hv, hbad]
        | some v =>
            simp only [hv]
            exact ih (offset + 1) qpos (cp * 16 + v) r next hbad

private theorem sd_parserHex4Digits_bad_offset_le {s : ParserState}
    {q base badReason rem offset qpos cp reason off : Nat}
    (hq : q ≤ s.n) (hqpos : qpos ≤ s.n)
    (h : parserHex4Digits s q base badReason rem offset qpos cp =
      .bad reason off) : off ≤ s.n := by
  revert h
  induction rem generalizing offset cp with
  | zero =>
      intro h
      simp [parserHex4Digits] at h
  | succ rem ih =>
      intro h
      unfold parserHex4Digits at h
      dsimp only at h
      by_cases hge : base + offset ≥ s.n
      · rw [if_pos hge] at h
        injection h with hr ho
        rw [← ho]
        exact hq
      · rw [if_neg hge] at h
        cases hv : hexDigit (parserDocByte s (base + offset)) with
        | none =>
            rw [hv] at h
            injection h with hr ho
            rw [← ho]
            exact hqpos
        | some v =>
            rw [hv] at h
            exact ih (offset := offset + 1) (cp := cp * 16 + v) h

private theorem sd_hexStepMatches_ok_inv {next : Nat}
    {res : ParserHexResult} {step : ModelFused.Step (Nat × Nat)} {cp : Nat}
    (h : sd_hexStepMatches next res step) (hres : res = .ok cp) :
    step = .done (cp, next) := by
  subst hres
  cases step with
  | done p =>
      simp only [sd_hexStepMatches] at h
      rw [h]
  | bad r => simp [sd_hexStepMatches] at h
  | depth o => simp [sd_hexStepMatches] at h
  | exhausted => simp [sd_hexStepMatches] at h

private theorem sd_hexStepMatches_bad_inv {next : Nat}
    {res : ParserHexResult} {step : ModelFused.Step (Nat × Nat)}
    {reason off : Nat}
    (h : sd_hexStepMatches next res step) (hres : res = .bad reason off) :
    ∃ rr : ModelFused.Refusal, step = .bad rr ∧
      sinkReasonOfModel rr.reason = reason ∧ rr.offset = off := by
  subst hres
  cases step with
  | done p => simp [sd_hexStepMatches] at h
  | bad rr =>
      simp only [sd_hexStepMatches] at h
      exact ⟨rr, rfl, h.1, h.2⟩
  | depth o => simp [sd_hexStepMatches] at h
  | exhausted => simp [sd_hexStepMatches] at h

private def sd_hiResult (s : ParserState) (q qpos i1 : Nat) :
    Except (Nat × Nat) Nat :=
  if i1 + 4 < s.n then
    match parserHex4At s (i1 + 1) with
    | some hx => .ok hx
    | none => .error (sinkReasonBadEscape, qpos)
  else
    match parserHex4Digits s q i1 sinkReasonBadEscape 4 1 qpos 0 with
    | .ok cp => .ok cp
    | .bad reason off => .error (reason, off)

private def sd_loResult (s : ParserState) (q qpos i2 : Nat) :
    Except (Nat × Nat) Nat :=
  if i2 + 5 < s.n then
    match parserHex4At s (i2 + 2) with
    | some hx => .ok hx
    | none => .error (sinkReasonUnpairedSurrogate, qpos)
  else
    match parserHex4Digits s q i2 sinkReasonUnpairedSurrogate 4 2 qpos 0 with
    | .ok lo => .ok lo
    | .bad reason off => .error (reason, off)

private theorem sd_hiResult_matches {s : ParserState} {q qpos i1 : Nat}
    (hdoc : s.n = s.doc.size) (hi1 : i1 = qpos + 1)
    (hq : q ≤ s.n) (hqpos : qpos ≤ s.n) :
    match sd_hiResult s q qpos i1 with
    | .ok hi =>
        ModelFused.hex4At s.doc q qpos 4 0 (qpos + 2) = .done (hi, qpos + 6)
    | .error (reason, off) =>
        ∃ rr : ModelFused.Refusal,
          ModelFused.hex4At s.doc q qpos 4 0 (qpos + 2) = .bad rr ∧
          sinkReasonOfModel rr.reason = reason ∧ rr.offset = off ∧
          off ≤ s.n := by
  unfold sd_hiResult
  by_cases hvalid : i1 + 4 < s.n
  · rw [if_pos hvalid]
    have hvalid' : (i1 + 1) + 3 < s.n := by omega
    have hxeq := sd_parserHex4At_eq_Hex4 (s := s) (idx := i1 + 1) hdoc hvalid'
    have hb0 := sd_parserDocByte_getElem? (s := s) (i := i1 + 1) hdoc (by omega)
    have hb1 := sd_parserDocByte_getElem? (s := s) (i := i1 + 2) hdoc (by omega)
    have hb2 := sd_parserDocByte_getElem? (s := s) (i := i1 + 3) hdoc (by omega)
    have hb3 := sd_parserDocByte_getElem? (s := s) (i := i1 + 4) hdoc (by omega)
    cases hx : Hex4 (parserDocByte s (i1 + 1)) (parserDocByte s (i1 + 2))
        (parserDocByte s (i1 + 3)) (parserDocByte s (i1 + 4)) with
    | some cp =>
        have hpx : parserHex4At s (i1 + 1) = some cp := by
          rw [hxeq, hx]
        rw [hpx]
        dsimp only
        have hb0' : s.doc[qpos + 2]? = some (parserDocByte s (i1 + 1)) := by
          simpa [hi1] using hb0
        have hb1' : s.doc[qpos + 3]? = some (parserDocByte s (i1 + 2)) := by
          simpa [hi1] using hb1
        have hb2' : s.doc[qpos + 4]? = some (parserDocByte s (i1 + 3)) := by
          simpa [hi1] using hb2
        have hb3' : s.doc[qpos + 5]? = some (parserDocByte s (i1 + 4)) := by
          simpa [hi1] using hb3
        exact hex4At_done_of_Hex4 hb0' hb1' hb2' hb3' hx
    | none =>
        have hpx : parserHex4At s (i1 + 1) = none := by
          rw [hxeq, hx]
        rw [hpx]
        dsimp only
        have hb0' : s.doc[qpos + 2]? = some (parserDocByte s (i1 + 1)) := by
          simpa [hi1] using hb0
        have hb1' : s.doc[qpos + 3]? = some (parserDocByte s (i1 + 2)) := by
          simpa [hi1] using hb1
        have hb2' : s.doc[qpos + 4]? = some (parserDocByte s (i1 + 3)) := by
          simpa [hi1] using hb2
        have hb3' : s.doc[qpos + 5]? = some (parserDocByte s (i1 + 4)) := by
          simpa [hi1] using hb3
        refine ⟨⟨.badEscape, qpos⟩, ?_, rfl, rfl, hqpos⟩
        exact sd_hex4At_bad_of_Hex4_none hb0' hb1' hb2' hb3' hx
  · rw [if_neg hvalid]
    have hm := sd_parserHex4Digits_matches (s := s) (hdoc := hdoc) q
      i1 sinkReasonBadEscape 4 1 qpos 0 .badEscape (qpos + 6) rfl
    have hloop := sd_hex4Loop_eq_hex4At (bs := s.doc) q qpos
      (badR := .badEscape) (next := qpos + 6) rfl rfl 4 0 (i1 + 1)
    have hm' : sd_hexStepMatches (qpos + 6)
        (parserHex4Digits s q i1 sinkReasonBadEscape 4 1 qpos 0)
        (ModelFused.hex4At s.doc q qpos 4 0 (i1 + 1)) := by
      simpa only [hloop] using hm
    have hidx : i1 + 1 = qpos + 2 := by omega
    rw [hidx] at hm'
    cases hres : parserHex4Digits s q i1 sinkReasonBadEscape 4 1 qpos 0 with
    | ok cp =>
        dsimp only
        exact sd_hexStepMatches_ok_inv hm' hres
    | bad reason off =>
        dsimp only
        obtain ⟨rr, hstep, hreason, hoff⟩ :=
          sd_hexStepMatches_bad_inv hm' hres
        have hle := sd_parserHex4Digits_bad_offset_le (s := s) (q := q)
          (base := i1) (badReason := sinkReasonBadEscape) (rem := 4)
          (offset := 1) (qpos := qpos) (cp := 0) hq hqpos hres
        exact ⟨rr, hstep, hreason, hoff, hle⟩

private theorem sd_loResult_matches {s : ParserState} {q qpos i2 : Nat}
    (hdoc : s.n = s.doc.size) (hi2 : i2 = qpos + 6)
    (hq : q ≤ s.n) (hqpos : qpos ≤ s.n) :
    match sd_loResult s q qpos i2 with
    | .ok lo =>
        ModelFused.hex4LowAt s.doc q qpos 4 0 (qpos + 8) =
          .done (lo, qpos + 12)
    | .error (reason, off) =>
        ∃ rr : ModelFused.Refusal,
          ModelFused.hex4LowAt s.doc q qpos 4 0 (qpos + 8) = .bad rr ∧
          sinkReasonOfModel rr.reason = reason ∧ rr.offset = off ∧
          off ≤ s.n := by
  unfold sd_loResult
  by_cases hvalid : i2 + 5 < s.n
  · rw [if_pos hvalid]
    have hvalid' : (i2 + 2) + 3 < s.n := by omega
    have hxeq := sd_parserHex4At_eq_Hex4 (s := s) (idx := i2 + 2) hdoc hvalid'
    have hb0 := sd_parserDocByte_getElem? (s := s) (i := i2 + 2) hdoc (by omega)
    have hb1 := sd_parserDocByte_getElem? (s := s) (i := i2 + 3) hdoc (by omega)
    have hb2 := sd_parserDocByte_getElem? (s := s) (i := i2 + 4) hdoc (by omega)
    have hb3 := sd_parserDocByte_getElem? (s := s) (i := i2 + 5) hdoc (by omega)
    cases hx : Hex4 (parserDocByte s (i2 + 2)) (parserDocByte s (i2 + 3))
        (parserDocByte s (i2 + 4)) (parserDocByte s (i2 + 5)) with
    | some lo =>
        have hpx : parserHex4At s (i2 + 2) = some lo := by
          rw [hxeq, hx]
        rw [hpx]
        dsimp only
        have hb0' : s.doc[qpos + 8]? = some (parserDocByte s (i2 + 2)) := by
          simpa [hi2] using hb0
        have hb1' : s.doc[qpos + 9]? = some (parserDocByte s (i2 + 3)) := by
          simpa [hi2] using hb1
        have hb2' : s.doc[qpos + 10]? = some (parserDocByte s (i2 + 4)) := by
          simpa [hi2] using hb2
        have hb3' : s.doc[qpos + 11]? = some (parserDocByte s (i2 + 5)) := by
          simpa [hi2] using hb3
        exact hex4LowAt_done_of_Hex4 hb0' hb1' hb2' hb3' hx
    | none =>
        have hpx : parserHex4At s (i2 + 2) = none := by
          rw [hxeq, hx]
        rw [hpx]
        dsimp only
        have hb0' : s.doc[qpos + 8]? = some (parserDocByte s (i2 + 2)) := by
          simpa [hi2] using hb0
        have hb1' : s.doc[qpos + 9]? = some (parserDocByte s (i2 + 3)) := by
          simpa [hi2] using hb1
        have hb2' : s.doc[qpos + 10]? = some (parserDocByte s (i2 + 4)) := by
          simpa [hi2] using hb2
        have hb3' : s.doc[qpos + 11]? = some (parserDocByte s (i2 + 5)) := by
          simpa [hi2] using hb3
        refine ⟨⟨.unpairedSurrogate, qpos⟩, ?_, rfl, rfl, hqpos⟩
        exact sd_hex4LowAt_bad_of_Hex4_none hb0' hb1' hb2' hb3' hx
  · rw [if_neg hvalid]
    have hm := sd_parserHex4Digits_matches (s := s) (hdoc := hdoc) q
      i2 sinkReasonUnpairedSurrogate 4 2 qpos 0 .unpairedSurrogate
      (qpos + 12) rfl
    have hloop := sd_hex4Loop_eq_hex4LowAt (bs := s.doc) q qpos
      (badR := .unpairedSurrogate) (next := qpos + 12) rfl rfl 4 0
      (i2 + 2)
    have hm' : sd_hexStepMatches (qpos + 12)
        (parserHex4Digits s q i2 sinkReasonUnpairedSurrogate 4 2 qpos 0)
        (ModelFused.hex4LowAt s.doc q qpos 4 0 (i2 + 2)) := by
      simpa only [hloop] using hm
    have hidx : i2 + 2 = qpos + 8 := by omega
    rw [hidx] at hm'
    cases hres : parserHex4Digits s q i2 sinkReasonUnpairedSurrogate 4 2 qpos 0 with
    | ok lo =>
        dsimp only
        exact sd_hexStepMatches_ok_inv hm' hres
    | bad reason off =>
        dsimp only
        obtain ⟨rr, hstep, hreason, hoff⟩ :=
          sd_hexStepMatches_bad_inv hm' hres
        have hle := sd_parserHex4Digits_bad_offset_le (s := s) (q := q)
          (base := i2) (badReason := sinkReasonUnpairedSurrogate) (rem := 4)
          (offset := 2) (qpos := qpos) (cp := 0) hq hqpos hres
        exact ⟨rr, hstep, hreason, hoff, hle⟩

private def sd_escapeResultMatches (n qpos : Nat)
    (res : Except (Nat × Nat) (Nat × Nat))
    (step : ModelFused.Step (Nat × Nat)) : Prop :=
  match res, step with
  | .ok p, .done p' => p = p'
  | .ok p, .bad rr =>
      IsNoncharacter p.1 = true ∧
        rr.reason = ModelFused.RefusalReason.noncharacter ∧
        rr.offset = qpos ∧ qpos ≤ n
  | .error (reason, off), .bad rr =>
      sinkReasonOfModel rr.reason = reason ∧ rr.offset = off ∧ off ≤ n
  | _, _ => False

private theorem sd_escapeResultMatches_of_error {n qpos : Nat}
    {res : Except (Nat × Nat) (Nat × Nat)}
    {step : ModelFused.Step (Nat × Nat)} {reason off : Nat}
    (h : sd_escapeResultMatches n qpos res step)
    (hres : res = .error (reason, off)) :
    ∃ rr : ModelFused.Refusal, step = .bad rr ∧
      sinkReasonOfModel rr.reason = reason ∧ rr.offset = off ∧ off ≤ n := by
  subst hres
  cases step with
  | done p => simp [sd_escapeResultMatches] at h
  | bad rr =>
      simp only [sd_escapeResultMatches] at h
      exact ⟨rr, rfl, h.1, h.2.1, h.2.2⟩
  | depth o => simp [sd_escapeResultMatches] at h
  | exhausted => simp [sd_escapeResultMatches] at h

private theorem sd_escapeResultMatches_ok {n qpos : Nat}
    {res : Except (Nat × Nat) (Nat × Nat)}
    {step : ModelFused.Step (Nat × Nat)}
    {p : Nat × Nat}
    (h : sd_escapeResultMatches n qpos res step)
    (hres : res = .ok p) :
    step = .done p ∨
    (IsNoncharacter p.1 = true ∧
      step = .bad ⟨.noncharacter, qpos⟩ ∧ qpos ≤ n) := by
  subst hres
  cases step with
  | done p' =>
      left
      simp only [sd_escapeResultMatches] at h
      rw [h]
  | bad rr =>
      right
      simp only [sd_escapeResultMatches] at h
      rcases rr with ⟨rrR, rrO⟩
      simp only at h
      refine ⟨h.1, ?_, h.2.2.2⟩
      rw [h.2.2.1, h.2.1]
  | depth o => simp [sd_escapeResultMatches] at h
  | exhausted => simp [sd_escapeResultMatches] at h

private def sd_refusalDenotes (s t : ParserState)
    (rr : ModelFused.Refusal) : Prop :=
  t.refusal = parserRefusalOfModel s rr ∧
  t.doc = s.doc ∧ t.n = s.n ∧ t.i = s.i ∧ t.cacheOn = s.cacheOn ∧
  t.keyCache = s.keyCache

private def sd_finishDenotes {S : Singletons}
    (effects : ParserStringEffects S) (s : ParserState)
    (bodyStart close : Nat) (codesSuffix : List Nat)
    (res : ScanOutcome ParserState) : Prop :=
  (ModelFused.bodyNonchar s.doc bodyStart close = none ∧
    ((∃ o' maxchar', res =
        stagedFinish effects s codesSuffix o' maxchar' close) ∨
     (∃ o' maxchar', res =
        stagedFinish effects { s with sawHigh := true } codesSuffix
          o' maxchar' close))) ∨
  (∃ k, ModelFused.bodyNonchar s.doc bodyStart close = some k ∧
    res = parserFailOutcome { s with sawHigh := true }
      sinkReasonNoncharacter k)

private theorem sd_staged_prepend_hrec {S : Singletons}
    {effects : ParserStringEffects S} {s : ParserState}
    {q bodyStart close fuel next : Nat}
    {o' max' : Nat} {rawHigh' : Bool} {codes codes' : List Nat}
    {cp : Nat}
    (happ : ∀ suffix : List Nat, codes' ++ suffix = codes ++ (cp :: suffix))
    (hrec : match ModelFused.decodeEscapedFrom s.doc q close next fuel with
      | .done suffix =>
          sd_finishDenotes effects s bodyStart close (codes' ++ suffix)
            (stagedDecodeAux effects q bodyStart close fuel s next o' max'
              rawHigh' codes')
      | .bad rr =>
          ∃ t, stagedDecodeAux effects q bodyStart close fuel s next o' max'
            rawHigh' codes' = .error t .refused ∧
            sd_refusalDenotes s t rr
      | .depth _ => True
      | .exhausted => True) :
    match ModelFused.Step.map (fun cs => cp :: cs)
        (ModelFused.decodeEscapedFrom s.doc q close next fuel) with
    | .done suffix =>
        sd_finishDenotes effects s bodyStart close (codes ++ suffix)
          (stagedDecodeAux effects q bodyStart close fuel s next o' max'
            rawHigh' codes')
    | .bad rr =>
        ∃ t, stagedDecodeAux effects q bodyStart close fuel s next o' max'
          rawHigh' codes' = .error t .refused ∧
          sd_refusalDenotes s t rr
    | .depth _ => True
    | .exhausted => True := by
  cases hstep : ModelFused.decodeEscapedFrom s.doc q close next fuel with
  | done suffix =>
      simp only [ModelFused.Step.map, hstep] at hrec ⊢
      rw [happ suffix] at hrec
      exact hrec
  | bad rr =>
      simp only [ModelFused.Step.map, hstep] at hrec ⊢
      exact hrec
  | depth o => simp [ModelFused.Step.map, hstep]
  | exhausted => simp [ModelFused.Step.map, hstep]


private theorem sd_refusalDenotes_fail {s : ParserState}
    {r : ModelFused.RefusalReason} {off : Nat} (hoff : off ≤ s.n) :
    ∃ t, parserFailOutcome s (sinkReasonOfModel r) off =
        .error t .refused ∧
      sd_refusalDenotes s t ⟨r, off⟩ := by
  refine ⟨{ s with refusal := parserRefusalOfModel s ⟨r, off⟩ }, ?_, ?_⟩
  · exact sd_parserFailOutcome_matches_model hoff
  · unfold sd_refusalDenotes parserRefusalOfModel
    simp [Nat.min_eq_left hoff]

private theorem sd_refusalDenotes_fail_sawHigh {s : ParserState}
    {r : ModelFused.RefusalReason} {off : Nat} (hoff : off ≤ s.n) :
    ∃ t, parserFailOutcome { s with sawHigh := true } (sinkReasonOfModel r)
        off = .error t .refused ∧
      sd_refusalDenotes s t ⟨r, off⟩ := by
  refine ⟨({ s with
      sawHigh := true
      refusal := parserRefusalOfModel s ⟨r, off⟩ } : ParserState), ?_, ?_⟩
  · unfold parserFailOutcome parserFailSource
    simp [parserRefusalOfModel, Nat.min_eq_left hoff]
  · unfold sd_refusalDenotes parserRefusalOfModel
    simp [Nat.min_eq_left hoff]

private theorem sd_parserEscCp?_eq_EscVal (e : UInt8) :
    (if e = 0x22 then some 0x22
     else if e = 0x5C then some 0x5C
     else if e = 0x2F then some 0x2F
     else if e = 0x62 then some 0x08
     else if e = 0x66 then some 0x0C
     else if e = 0x6E then some 0x0A
     else if e = 0x72 then some 0x0D
     else if e = 0x74 then some 0x09
     else none) = EscVal e := by
  unfold EscVal
  repeat' split
  all_goals simp_all

private theorem sd_twScanFrom_nonchar_false_of_all_lt
    (L : List Nat) (b1 b2 : Nat)
    (h : ∀ x ∈ L, x < 0xED) :
    (Zjson.ParserProof.StringBytes.twScanFrom L b1 false b2).nonchar =
      false := by
  induction L generalizing b1 b2 with
  | nil =>
      simp [Zjson.ParserProof.StringBytes.twScanFrom_nil]
  | cons a t ih =>
      have ha : a < 0xED := h a (by simp)
      have ht : ∀ x ∈ t, x < 0xED := fun x hx => h x (by simp [hx])
      rw [Zjson.ParserProof.StringBytes.twScanFrom_skip
        (b := a) (t := t) (base := b1) (found := false) (nc := b2) ha]
      exact ih (b1 + 1) b2 ht

private theorem sd_mem_slice_getElem? {bs : Bytes} {lo to : Nat} {x : UInt8}
    (hx : x ∈ ((bs.drop lo).take (to - lo)).toList) :
    ∃ j, lo ≤ j ∧ j < to ∧ bs[j]? = some x := by
  rw [ByteString.toList_take, ByteString.toList_drop] at hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨k, hk, hxget⟩
  have hlenTake : (List.take (to - lo)
      (List.drop lo (ByteArray.toList bs))).length =
      min (to - lo) (List.drop lo (ByteArray.toList bs)).length := by
    rw [List.length_take]
  have hklt : k < to - lo := by
    have hk' := hk
    rw [hlenTake] at hk'
    omega
  have htakeng : (List.take (to - lo)
      (List.drop lo (ByteArray.toList bs)))[k]? = some x := by
    rw [List.getElem?_eq_getElem hk, hxget]
  have hdropng : (List.drop lo (ByteArray.toList bs))[k]? = some x := by
    rwa [List.getElem?_take_of_lt hklt] at htakeng
  have hdoclist : (ByteArray.toList bs)[lo + k]? = some x := by
    rw [List.getElem?_drop] at hdropng
    simpa [Nat.add_comm] using hdropng
  have hdocget : bs[lo + k]? = some x := by
    rwa [ByteString.toList_getElem?_eq_getElem?] at hdoclist
  exact ⟨lo + k, by omega, by omega, hdocget⟩

private theorem sd_six_bytes_lt_ed {bs : Bytes} {base : Nat}
    {b0 b1 b2 b3 b4 b5 : UInt8}
    (h0 : bs[base]? = some b0) (h1 : bs[base + 1]? = some b1)
    (h2 : bs[base + 2]? = some b2) (h3 : bs[base + 3]? = some b3)
    (h4 : bs[base + 4]? = some b4) (h5 : bs[base + 5]? = some b5)
    (hb0 : b0.toNat < 0x80) (hb1 : b1.toNat < 0x80)
    (hb2 : b2.toNat < 0x80) (hb3 : b3.toNat < 0x80)
    (hb4 : b4.toNat < 0x80) (hb5 : b5.toNat < 0x80) :
    ∀ j, base ≤ j → j < base + 6 → ∃ b : UInt8,
      bs[j]? = some b ∧ b.toNat < 0x80 := by
  intro j hj0 hj1
  by_cases e0 : j = base
  · subst j; exact ⟨b0, h0, hb0⟩
  by_cases e1 : j = base + 1
  · subst j; exact ⟨b1, by simpa using h1, hb1⟩
  by_cases e2 : j = base + 2
  · subst j; exact ⟨b2, by simpa using h2, hb2⟩
  by_cases e3 : j = base + 3
  · subst j; exact ⟨b3, by simpa using h3, hb3⟩
  by_cases e4 : j = base + 4
  · subst j; exact ⟨b4, by simpa using h4, hb4⟩
  have e5 : j = base + 5 := by omega
  subst j; exact ⟨b5, by simpa using h5, hb5⟩

private theorem sd_toNat_lt80_of_lt {b : UInt8} (h : b < 0x80) :
    b.toNat < 0x80 := by
  rw [UInt8.lt_iff_toNat_lt] at h
  have h128 : (0x80 : UInt8).toNat = 128 := by decide
  rw [h128] at h
  simpa using h

private theorem escVal_lt {e : UInt8} {c : Nat} (h : EscVal e = some c) :
    e < 0x80 := by
  unfold EscVal at h
  split at h <;> simp_all [UInt8.lt_iff_toNat_lt]

private theorem hexVal_lt {b : UInt8} {v : Nat} (h : HexVal b = some v) :
    b < 0x80 := by
  unfold HexVal at h
  split at h
  · rename_i hd
    simp only [IsDigitB, Bool.and_eq_true, decide_eq_true_eq,
      UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, UInt8.lt_iff_toNat_lt] at hd ⊢
    omega
  · rename_i hd
    split at h
    · rename_i hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        UInt8.toNat_ofNat, UInt8.lt_iff_toNat_lt] at hu ⊢
      omega
    · split at h
      · rename_i hl
        simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          UInt8.toNat_ofNat, UInt8.lt_iff_toNat_lt] at hl ⊢
        omega
      · simp at h

private theorem sd_escapeAt_done_bytes_lt_ed {bs : Bytes} {q qpos : Nat}
    {e : UInt8} {c next : Nat}
    (hbs0 : bs[qpos]? = some 0x5C)
    (hbs1 : bs[qpos + 1]? = some e)
    (h : ModelFused.escapeAt bs q qpos e = .done (c, next)) :
    ∀ j, qpos ≤ j → j < next → ∃ b : UInt8,
      bs[j]? = some b ∧ b.toNat < 0x80 := by
  rcases ModelFused.escapeAt_done_inv h with
    ⟨c', hv, hc, hnext⟩ | ⟨he75, hcase⟩
  · intro j hj0 hj1
    have he_lt : e.toNat < 0x80 := sd_toNat_lt80_of_lt (escVal_lt hv)
    subst next
    by_cases e0 : j = qpos
    · subst j; exact ⟨0x5C, hbs0, by decide⟩
    · have e1 : j = qpos + 1 := by omega
      subst j
      exact ⟨e, hbs1, he_lt⟩
  · rcases hcase with
      ⟨d0, d1, d2, d3, p0, p1, p2, p3, hc, hs, hnc, hnext6⟩ |
      ⟨d0, d1, d2, d3, e0, e1, e2, e3, hi, lo,
        p0, p1, p2, p3, p6, p7, q0, q1, q2, q3,
        hhi, hlo, hh1, hh2, hl1, hl2, hcp, hnc, hnext12⟩
    · intro j hj0 hj1
      have hb1 : bs[qpos + 1]? = some 0x75 := by
        simpa [he75] using hbs1
      obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ :=
        hex4_vals hc
      have hl0 := sd_toNat_lt80_of_lt (hexVal_lt hv0)
      have hl1 := sd_toNat_lt80_of_lt (hexVal_lt hv1)
      have hl2 := sd_toNat_lt80_of_lt (hexVal_lt hv2)
      have hl3 := sd_toNat_lt80_of_lt (hexVal_lt hv3)
      subst next
      exact sd_six_bytes_lt_ed (bs := bs) (base := qpos)
        (b0 := 0x5C) (b1 := 0x75)
        (b2 := d0) (b3 := d1) (b4 := d2) (b5 := d3)
        hbs0 hb1 (by simpa using p0) (by simpa using p1)
        (by simpa using p2) (by simpa using p3)
        (by decide) (by decide) hl0 hl1 hl2 hl3 j hj0 hj1
    · intro j hj0 hj1
      have hb1 : bs[qpos + 1]? = some 0x75 := by
        simpa [he75] using hbs1
      obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩⟩ :=
        hex4_vals hhi
      obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩, ⟨w2, hw2⟩, ⟨w3, hw3⟩⟩ :=
        hex4_vals hlo
      have hl0 := sd_toNat_lt80_of_lt (hexVal_lt hv0)
      have hl1 := sd_toNat_lt80_of_lt (hexVal_lt hv1)
      have hl2 := sd_toNat_lt80_of_lt (hexVal_lt hv2)
      have hl3 := sd_toNat_lt80_of_lt (hexVal_lt hv3)
      have hm0 := sd_toNat_lt80_of_lt (hexVal_lt hw0)
      have hm1 := sd_toNat_lt80_of_lt (hexVal_lt hw1)
      have hm2 := sd_toNat_lt80_of_lt (hexVal_lt hw2)
      have hm3 := sd_toNat_lt80_of_lt (hexVal_lt hw3)
      subst next
      by_cases hleft : j < qpos + 6
      · exact sd_six_bytes_lt_ed (bs := bs) (base := qpos)
          (b0 := 0x5C) (b1 := 0x75)
          (b2 := d0) (b3 := d1) (b4 := d2) (b5 := d3)
          hbs0 hb1 (by simpa using p0) (by simpa using p1)
          (by simpa using p2) (by simpa using p3)
          (by decide) (by decide) hl0 hl1 hl2 hl3 j hj0 hleft
      · have hj0' : qpos + 6 ≤ j := by omega
        have hj1' : j < qpos + 6 + 6 := by omega
        exact sd_six_bytes_lt_ed (bs := bs) (base := qpos + 6)
          (b0 := 0x5C) (b1 := 0x75)
          (b2 := e0) (b3 := e1) (b4 := e2) (b5 := e3)
          p6 (by simpa using p7) (by simpa using q0) (by simpa using q1)
          (by simpa using q2) (by simpa using q3)
          (by decide) (by decide) hm0 hm1 hm2 hm3 j hj0' hj1'

private theorem sd_bodyNonchar_none_of_all_lt_ed {bs : Bytes}
    {lo to : Nat}
    (h : ∀ j, lo ≤ j → j < to → ∃ b : UInt8,
      bs[j]? = some b ∧ b.toNat < 0xED) :
    ModelFused.bodyNonchar bs lo to = none := by
  rw [ModelFused.bodyNonchar_eq_none_iff]
  apply sd_twScanFrom_nonchar_false_of_all_lt
  intro x hx
  rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
  obtain ⟨j, hjlo, hjhi, hget⟩ := sd_mem_slice_getElem? hb
  obtain ⟨b', hget', hlt'⟩ := h j hjlo hjhi
  rw [hget] at hget'
  injection hget' with hEq
  rw [hEq]
  exact hlt'

private theorem sd_bodyNonchar_transfer_escape {bs : Bytes}
    {q qpos close : Nat} {e : UInt8} {c next : Nat}
    (hbs0 : bs[qpos]? = some 0x5C)
    (hbs1 : bs[qpos + 1]? = some e)
    (hesc : ModelFused.escapeAt bs q qpos e = .done (c, next))
    (hi : qpos < close)
    (hsub : ModelFused.bodyNonchar bs next close = none) :
    ModelFused.bodyNonchar bs qpos close = none := by
  by_cases hle : next ≤ close
  · rcases ModelFused.escapeAt_done_inv hesc with
      ⟨c', hv, hc, hnext⟩ | ⟨he75, hcase⟩
    · have he_lt : e.toNat < 0xED := escVal_toNat_lt hv
      subst next
      exact (bodyNonchar_esc2 hbs0 hbs1 he_lt hle).mpr hsub
    · rcases hcase with
        ⟨d0, d1, d2, d3, p0, p1, p2, p3, hx, hs, hnc, hnext6⟩ |
        ⟨d0, d1, d2, d3, e0, e1, e2, e3, hiNat, loNat,
          p0, p1, p2, p3, p6, p7, q0, q1, q2, q3,
          hhi, hlo, hh1, hh2, hl1, hl2, hcp, hnc, hnext12⟩
      · have hb1 : bs[qpos + 1]? = some 0x75 := by
          simpa [he75] using hbs1
        subst next
        exact (bodyNonchar_esc6 hbs0 hb1 p0 p1 p2 p3 hx hle).mpr hsub
      · have hb1 : bs[qpos + 1]? = some 0x75 := by
          simpa [he75] using hbs1
        subst next
        exact (bodyNonchar_esc12 hbs0 hb1 p0 p1 p2 p3 p6 p7
          q0 q1 q2 q3 hhi hlo hle).mpr hsub
  · exact sd_bodyNonchar_none_of_all_lt_ed (bs := bs)
      (lo := qpos) (to := close) (by
        intro j hj0 hj1
        obtain ⟨b, hb, hlt⟩ :=
          sd_escapeAt_done_bytes_lt_ed hbs0 hbs1 hesc j hj0 (by omega)
        exact ⟨b, hb, by omega⟩)

private theorem sd_invariant_extend_escape {S : Singletons}
    {s : ParserState} {q bodyStart qpos : Nat}
    {e : UInt8} {c next : Nat}
    (hinv : ParserInv S s)
    (hprev : ∀ j, bodyStart ≤ j → j < qpos →
      (parserDocByte s j).toNat < 0x80)
    (hbs0 : s.doc[qpos]? = some 0x5C)
    (hbs1 : s.doc[qpos + 1]? = some e)
    (hesc : ModelFused.escapeAt s.doc q qpos e = .done (c, next))
    (hstart : bodyStart ≤ qpos) :
    ∀ j, bodyStart ≤ j → j < next →
      (parserDocByte s j).toNat < 0x80 := by
  intro j hjlo hjhi
  by_cases hji : j < qpos
  · exact hprev j hjlo hji
  · have hle : qpos ≤ j := by omega
    obtain ⟨b, hb, hlt⟩ :=
      sd_escapeAt_done_bytes_lt_ed hbs0 hbs1 hesc j hle hjhi
    have hltn : j < s.n := by
      have hlen := (ByteString.getElem?_eq_some_iff.mp hb).1
      rw [ByteString.length_eq_size] at hlen
      have hdoc := hinv.docShape
      omega
    have hdb := sd_parserDocByte_getElem? hinv.docShape hltn
    rw [hdb] at hb
    injection hb with hEq
    rw [hEq]
    exact hlt


private theorem sd_parserStagedUnicodeEscape_eq (s : ParserState)
    (q qpos i1 : Nat) :
    parserStagedUnicodeEscape s q qpos i1 =
      (match sd_hiResult s q qpos i1 with
       | .error err => .error err
       | .ok hi =>
         let i2 := i1 + 5
         if 0xD800 ≤ hi ∧ hi ≤ 0xDFFF then
           if 0xDC00 ≤ hi then
             .error (sinkReasonUnpairedSurrogate, qpos)
           else if i2 ≥ s.n then
             .error (sinkReasonUnexpectedEnd, q)
           else if parserDocByte s i2 ≠ 0x5C then
             .error (sinkReasonUnpairedSurrogate, qpos)
           else if i2 + 1 ≥ s.n then
             .error (sinkReasonUnexpectedEnd, q)
           else if parserDocByte s (i2 + 1) ≠ 0x75 then
             .error (sinkReasonUnpairedSurrogate, qpos)
           else
             match sd_loResult s q qpos i2 with
             | .error err => .error err
             | .ok lo =>
               if lo < 0xDC00 ∨ lo > 0xDFFF then
                 .error (sinkReasonUnpairedSurrogate, qpos)
               else
                 .ok (0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00)),
                   i2 + 6)
         else .ok (hi, i2)) := by
  unfold parserStagedUnicodeEscape sd_hiResult sd_loResult
  dsimp only

private theorem sd_parserStagedUnicodeEscape_matches {s : ParserState}
    {q qpos i1 : Nat} (hdoc : s.n = s.doc.size)
    (hi1 : i1 = qpos + 1) (hq : q ≤ s.n) (hqpos : qpos ≤ s.n) :
    sd_escapeResultMatches s.n qpos
      (parserStagedUnicodeEscape s q qpos i1)
      (ModelFused.escapeAt s.doc q qpos 0x75) := by
  subst i1
  rw [sd_parserStagedUnicodeEscape_eq]
  unfold ModelFused.escapeAt
  rw [show EscVal (0x75 : UInt8) = none from rfl]
  dsimp only
  rw [if_pos rfl]
  have hhiM := sd_hiResult_matches (s := s) (q := q) (qpos := qpos)
    (i1 := qpos + 1) hdoc rfl hq hqpos
  cases hhi : sd_hiResult s q qpos (qpos + 1) with
  | error err =>
      obtain ⟨reason, off⟩ := err
      rw [hhi] at hhiM
      dsimp only at hhiM
      obtain ⟨rr, hstep, hreason, hoff, hle⟩ := hhiM
      dsimp only
      rw [hstep]
      simp only [sd_escapeResultMatches]
      exact ⟨hreason, hoff, hle⟩
  | ok hi =>
      rw [hhi] at hhiM
      dsimp only at hhiM
      dsimp only
      rw [hhiM]
      dsimp only
      have harith : qpos + 1 + 5 = qpos + 6 := by omega
      have harith2 : qpos + 6 + 1 = qpos + 7 := by omega
      have harith3 : qpos + 6 + 6 = qpos + 12 := by omega
      simp only [harith, harith2, harith3]
      by_cases hsur : 0xD800 ≤ hi ∧ hi ≤ 0xDFFF
      · simp only [if_pos hsur]
        by_cases hdc : 0xDC00 ≤ hi
        · simp only [if_pos hdc]
          simp [sd_escapeResultMatches, sinkReasonOfModel, hqpos]
        · simp only [if_neg hdc]
          cases hget1 : s.doc[qpos + 6]? with
          | none =>
              have hge : qpos + 6 ≥ s.n := by
                have hnot : ¬ qpos + 6 < s.n := by
                  intro hlt
                  have hlt' : qpos + 6 < s.doc.length := by
                    rw [ByteString.length_eq_size]
                    omega
                  have hs := ByteString.getElem?_eq_getElem hlt'
                  rw [hs] at hget1
                  cases hget1
                exact Nat.le_of_not_lt hnot
              simp only [hget1, if_pos hge]
              simp [sd_escapeResultMatches, sinkReasonOfModel, hq]
          | some b1 =>
              have hlt1 : qpos + 6 < s.n := by
                have hlt := (ByteString.getElem?_eq_some_iff.mp hget1).1
                rw [ByteString.length_eq_size] at hlt
                omega
              have hdocb1 : parserDocByte s (qpos + 6) = b1 := by
                have hdb := sd_parserDocByte_getElem? hdoc hlt1
                rw [hdb] at hget1
                exact Option.some.inj hget1
              have hge6 : ¬ (qpos + 6 ≥ s.n) := by omega
              simp only [hget1, hdocb1, if_neg hge6]
              by_cases hb1 : b1 ≠ 0x5C
              · simp only [if_pos hb1]
                simp [sd_escapeResultMatches, sinkReasonOfModel, hqpos]
              · simp only [if_neg hb1]
                cases hget2 : s.doc[qpos + 7]? with
                | none =>
                    have hge7 : qpos + 7 ≥ s.n := by
                      have hnot : ¬ qpos + 7 < s.n := by
                        intro hlt
                        have hlt' : qpos + 7 < s.doc.length := by
                          rw [ByteString.length_eq_size]
                          omega
                        have hs := ByteString.getElem?_eq_getElem hlt'
                        rw [hs] at hget2
                        cases hget2
                      exact Nat.le_of_not_lt hnot
                    simp only [hget2, if_pos hge7]
                    simp [sd_escapeResultMatches, sinkReasonOfModel, hq]
                | some b2 =>
                    have hlt7 : qpos + 7 < s.n := by
                      have hlt := (ByteString.getElem?_eq_some_iff.mp hget2).1
                      rw [ByteString.length_eq_size] at hlt
                      omega
                    have hdocb2 : parserDocByte s (qpos + 7) = b2 := by
                      have hdb := sd_parserDocByte_getElem? hdoc hlt7
                      rw [hdb] at hget2
                      exact Option.some.inj hget2
                    have hge7' : ¬ (qpos + 7 ≥ s.n) := by omega
                    simp only [hget2, hdocb2, if_neg hge7']
                    by_cases hb2 : b2 ≠ 0x75
                    · simp only [if_pos hb2]
                      simp [sd_escapeResultMatches, sinkReasonOfModel, hqpos]
                    · simp only [if_neg hb2]
                      have hloM := sd_loResult_matches (s := s) (q := q)
                        (qpos := qpos) (i2 := qpos + 6) hdoc rfl hq hqpos
                      cases hlo : sd_loResult s q qpos (qpos + 6) with
                      | error err =>
                          obtain ⟨reason, off⟩ := err
                          rw [hlo] at hloM
                          dsimp only at hloM
                          obtain ⟨rr, hstep, hreason, hoff, hle⟩ := hloM
                          dsimp only
                          rw [hstep]
                          simp only [sd_escapeResultMatches]
                          exact ⟨hreason, hoff, hle⟩
                      | ok lo =>
                          rw [hlo] at hloM
                          dsimp only at hloM
                          dsimp only
                          rw [hloM]
                          dsimp only
                          by_cases hrange : 0xDC00 ≤ lo ∧ lo ≤ 0xDFFF
                          · have hnot : ¬ (lo < 0xDC00 ∨ lo > 0xDFFF) := by omega
                            have h1024 : (1024 : Nat) = 0x400 := by decide
                            simp only [if_neg hnot, if_pos hrange, h1024,
                              Nat.add_assoc]
                            cases hnc : IsNoncharacter
                                (0x10000 +
                                  ((hi - 0xD800) * 0x400 + (lo - 0xDC00))) with
                            | false =>
                                simp [sd_escapeResultMatches, Nat.add_assoc, hnc]
                            | true =>
                                simp [sd_escapeResultMatches, Nat.add_assoc, hnc,
                                  hqpos]
                          · have hdisj : lo < 0xDC00 ∨ lo > 0xDFFF := by omega
                            simp only [if_pos hdisj, if_neg hrange]
                            simp [sd_escapeResultMatches, sinkReasonOfModel, hqpos]
      · by_cases hnc : IsNoncharacter hi = true
        · simp [sd_escapeResultMatches, hsur, hnc, hqpos]
        · simp [sd_escapeResultMatches, hsur, hnc]

private theorem sd_stagedDecodeAux_matches {S : Singletons}
    {effects : ParserStringEffects S} (q bodyStart close : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i o maxchar : Nat)
      (rawHigh : Bool) (codes : List Nat),
      ParserInv S s → q = s.i → bodyStart ≤ close →
      bodyStart ≤ i → close ≤ s.n → close - i < fuel →
      (rawHigh = false → ∀ j, bodyStart ≤ j → j < i →
        (parserDocByte s j).toNat < 0x80) →
      match ModelFused.decodeEscapedFrom s.doc q close i fuel with
      | .done suffix =>
          sd_finishDenotes effects s bodyStart close (codes ++ suffix)
            (stagedDecodeAux effects q bodyStart close fuel s i o maxchar
              rawHigh codes)
      | .bad rr =>
          ∃ t, stagedDecodeAux effects q bodyStart close fuel s i o maxchar
              rawHigh codes = .error t .refused ∧
            sd_refusalDenotes s t rr
      | .depth _ => True
      | .exhausted => True := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i o maxchar rawHigh codes hinv hq hbody hstarti hclose hfuel hasc
      omega
  | succ fuel ih =>
      intro s i o maxchar rawHigh codes hinv hq hbody hstarti hclose hfuel hasc
      have hdoc : s.n = s.doc.size := hinv.docShape
      have hqle : q ≤ s.n := by
        rw [hq]
        exact hinv.cursorBound
      have hlenDoc : s.doc.length = s.n := by
        rw [ByteString.length_eq_size]
        exact hdoc.symm
      unfold ModelFused.decodeEscapedFrom stagedDecodeAux
      dsimp only
      by_cases hge : i ≥ close
      · simp only [if_pos hge]
        cases rawHigh with
        | false =>
            have hbn : ModelFused.bodyNonchar s.doc bodyStart close = none := by
              apply sd_bodyNonchar_none_of_docByte_lt80 hdoc
              intro j hjlo hjhi
              exact hasc rfl j hjlo (by omega)
            refine Or.inl ⟨hbn, Or.inl ⟨o, maxchar, ?_⟩⟩
            simp
        | true =>
            cases hnon : ModelFused.bodyNonchar
                ({ s with sawHigh := true } : ParserState).doc bodyStart close with
            | some k =>
                refine Or.inr ⟨k, ?_, ?_⟩
                · simpa using hnon
                · simp [hnon]
            | none =>
                refine Or.inl ⟨?_, Or.inr ⟨o, maxchar, ?_⟩⟩
                · simpa using hnon
                · simp [hnon]
      · simp only [if_neg hge]
        have hilt : i < close := by omega
        have hiln : i < s.n := by omega
        have hdocget := sd_parserDocByte_getElem? hdoc hiln
        rw [hdocget]
        dsimp only
        by_cases hctrl : parserDocByte s i < 0x20
        · simp only [if_pos hctrl]
          have hfail := sd_refusalDenotes_fail (s := s)
            (r := .controlCharacter) (off := i) (by omega)
          simpa [sinkReasonOfModel] using hfail
        · simp only [if_neg hctrl]
          by_cases hbs : parserDocByte s i = 0x5C
          · have hbsn : ¬ (parserDocByte s i ≠ 0x5C) := by simp [hbs]
            simp only [if_pos hbs, if_neg hbsn]
            by_cases hge1 : i + 1 ≥ s.n
            · have hnone1 : s.doc[i + 1]? = none := by
                cases hget : s.doc[i + 1]? with
                | none => rfl
                | some b =>
                    have hlt := (ByteString.getElem?_eq_some_iff.mp hget).1
                    rw [ByteString.length_eq_size] at hlt
                    have : i + 1 < s.n := by omega
                    omega
              rw [hnone1]
              simp only [if_pos hge1]
              have hfail := sd_refusalDenotes_fail (s := s)
                (r := .unexpectedEnd) (off := q) hqle
              simpa [sinkReasonOfModel] using hfail
            · simp only [if_neg hge1]
              have hlt1n : i + 1 < s.n := by omega
              have hdocget1 := sd_parserDocByte_getElem? hdoc hlt1n
              rw [hdocget1]
              dsimp only
              by_cases hue : parserDocByte s (i + 1) = 0x75
              · simp only [if_pos hue]
                rw [hue]
                have hb0s : s.doc[i]? = some 0x5C := by
                  simpa [hbs] using hdocget
                have hb1s : s.doc[i + 1]? = some 0x75 := by
                  simpa [hue] using hdocget1
                have hrel := sd_parserStagedUnicodeEscape_matches (s := s)
                  (q := q) (qpos := i) (i1 := i + 1)
                  hdoc rfl hqle (by omega)
                cases hesc : parserStagedUnicodeEscape s q i (i + 1) with
                | error err =>
                    obtain ⟨reason, off⟩ := err
                    rcases sd_escapeResultMatches_of_error hrel hesc with
                      ⟨rr, hstep, hreason, hoff, hleOff⟩
                    simp only [hesc]
                    rw [hstep]
                    rcases rr with ⟨rrR, rrO⟩
                    have hoff' : rrO = off := hoff
                    have hleR : rrO ≤ s.n := by omega
                    have hfail := sd_refusalDenotes_fail (s := s)
                      (r := rrR) (off := rrO) hleR
                    simpa [hreason, hoff'] using hfail
                | ok pc =>
                    obtain ⟨cp, next⟩ := pc
                    rcases sd_escapeResultMatches_ok hrel hesc with
                      hdone | ⟨hncBool, hbadEq, hqposle⟩
                    · simp only [hesc]
                      rw [hdone]
                      dsimp only
                      have hncFalse : IsNoncharacter cp = false := by
                        rcases ModelFused.escapeAt_done_inv hdone with
                          ⟨c', hv, hc, hnext⟩ | ⟨he75, hcase⟩
                        · rw [show EscVal (0x75 : UInt8) = none from rfl] at hv
                          cases hv
                        · rcases hcase with
                            ⟨d0, d1, d2, d3, p0, p1, p2, p3,
                              hx, hs, hnc, hnext⟩ |
                            ⟨d0, d1, d2, d3, e0, e1, e2, e3, hiNat, loNat,
                              p0, p1, p2, p3, p6, p7, q0, q1, q2, q3,
                              hhi, hlo, hh1, hh2, hl1, hl2, hcp, hnc, hnext⟩
                          · exact hnc
                          · exact hnc
                      by_cases hnc : IsNoncharacter cp = true
                      · rw [hncFalse] at hnc
                        cases hnc
                      · simp only [if_neg hnc]
                        have hnextge : i + 1 ≤ next :=
                          ModelFused.escapeAt_next_ge hdone
                        have hfuelNext : close - next < fuel := by
                          by_cases hle : next ≤ close
                          · have : close - i ≤ fuel := by omega
                            omega
                          · have hfuelpos : 0 < fuel := by omega
                            have hsub : close - next = 0 := Nat.sub_eq_zero_of_le (by omega)
                            omega
                        have hasc' : rawHigh = false →
                            ∀ j, bodyStart ≤ j → j < next →
                              (parserDocByte s j).toNat < 0x80 := by
                          intro hraw
                          exact sd_invariant_extend_escape (S := S) (q := q)
                            (bodyStart := bodyStart) (qpos := i) (e := 0x75)
                            (c := cp) (next := next) hinv (hasc hraw)
                            hb0s hb1s hdone hstarti
                        have hrec := ih s next (o + 1) (Nat.max maxchar cp)
                          rawHigh (codes ++ [cp]) hinv hq hbody
                          (by omega) hclose hfuelNext hasc'
                        have happ : ∀ suffix : List Nat,
                            (codes ++ [cp]) ++ suffix =
                              codes ++ (cp :: suffix) := by
                          intro suffix
                          simp [List.append_assoc]
                        exact sd_staged_prepend_hrec (S := S)
                          (effects := effects) (s := s) (q := q)
                          (bodyStart := bodyStart) (close := close)
                          (fuel := fuel) (next := next) (o' := o + 1)
                          (max' := Nat.max maxchar cp) (rawHigh' := rawHigh)
                          (codes := codes) (codes' := codes ++ [cp])
                          (cp := cp) happ hrec
                    · simp only [hesc]
                      simp only [if_pos hncBool]
                      rw [hbadEq]
                      have hfail := sd_refusalDenotes_fail (s := s)
                        (r := .noncharacter) (off := i) (by omega)
                      simpa [sinkReasonOfModel] using hfail
              · simp only [if_neg hue]
                rw [sd_parserEscCp?_eq_EscVal (parserDocByte s (i + 1))]
                cases hev : EscVal (parserDocByte s (i + 1)) with
                | none =>
                    have hesc_bad :
                        ModelFused.escapeAt s.doc q i
                          (parserDocByte s (i + 1)) =
                          .bad ⟨.badEscape, i⟩ := by
                      unfold ModelFused.escapeAt
                      rw [hev]
                      simp only [if_neg hue]
                    rw [hesc_bad]
                    have hfail := sd_refusalDenotes_fail (s := s)
                      (r := .badEscape) (off := i) (by omega)
                    simpa [sinkReasonOfModel] using hfail
                | some cp =>
                    have hesc_done :
                        ModelFused.escapeAt s.doc q i
                          (parserDocByte s (i + 1)) =
                          .done (cp, i + 2) :=
                      ModelFused.escapeAt_short hev
                    rw [hesc_done]
                    dsimp only
                    have hbs0 : s.doc[i]? = some 0x5C := by
                      simpa [hbs] using hdocget
                    have hbs1 : s.doc[i + 1]? =
                        some (parserDocByte s (i + 1)) := hdocget1
                    have hfuelNext : close - (i + 2) < fuel := by
                      by_cases hle : i + 2 ≤ close
                      · have : close - i ≤ fuel := by omega
                        omega
                      · have hfuelpos : 0 < fuel := by omega
                        have hsub : close - (i + 2) = 0 :=
                          Nat.sub_eq_zero_of_le (by omega)
                        omega
                    have hasc' : rawHigh = false →
                        ∀ j, bodyStart ≤ j → j < i + 2 →
                          (parserDocByte s j).toNat < 0x80 := by
                      intro hraw
                      exact sd_invariant_extend_escape (S := S) (q := q)
                        (bodyStart := bodyStart) (qpos := i)
                        (e := parserDocByte s (i + 1)) (c := cp)
                        (next := i + 2) hinv (hasc hraw) hbs0 hbs1
                        hesc_done hstarti
                    have hrec := ih s (i + 2) (o + 1) (Nat.max maxchar cp)
                      rawHigh (codes ++ [cp]) hinv hq hbody
                      (by omega) hclose hfuelNext hasc'
                    have happ : ∀ suffix : List Nat,
                        (codes ++ [cp]) ++ suffix =
                          codes ++ (cp :: suffix) := by
                      intro suffix
                      simp [List.append_assoc]
                    exact sd_staged_prepend_hrec (S := S)
                      (effects := effects) (s := s) (q := q)
                      (bodyStart := bodyStart) (close := close)
                      (fuel := fuel) (next := i + 2) (o' := o + 1)
                      (max' := Nat.max maxchar cp) (rawHigh' := rawHigh)
                      (codes := codes) (codes' := codes ++ [cp])
                      (cp := cp) happ hrec
          · simp only [if_neg hbs, if_pos hbs]
            by_cases hascii : parserDocByte s i < 0x80
            · simp only [if_pos hascii]
              have hfuelNext : close - (i + 1) < fuel := by omega
              have hasc' : rawHigh = false →
                  ∀ j, bodyStart ≤ j → j < i + 1 →
                    (parserDocByte s j).toNat < 0x80 := by
                intro hraw j hjlo hjhi
                by_cases hji : j < i
                · exact hasc hraw j hjlo hji
                · have hjeq : j = i := by omega
                  subst j
                  exact sd_toNat_lt80_of_lt hascii
              have hrec := ih s (i + 1) (o + 1)
                (Nat.max maxchar (parserDocByte s i).toNat)
                rawHigh (codes ++ [(parserDocByte s i).toNat])
                hinv hq hbody (by omega) hclose hfuelNext hasc'
              have happ : ∀ suffix : List Nat,
                  (codes ++ [(parserDocByte s i).toNat]) ++ suffix =
                    codes ++ ((parserDocByte s i).toNat :: suffix) := by
                intro suffix
                simp [List.append_assoc]
              exact sd_staged_prepend_hrec (S := S)
                (effects := effects) (s := s) (q := q)
                (bodyStart := bodyStart) (close := close)
                (fuel := fuel) (next := i + 1) (o' := o + 1)
                (max' := Nat.max maxchar (parserDocByte s i).toNat)
                (rawHigh' := rawHigh) (codes := codes)
                (codes' := codes ++ [(parserDocByte s i).toNat])
                (cp := (parserDocByte s i).toNat) happ hrec
            · simp only [if_neg hascii]
              cases hutf : ModelFused.utf8Step s.doc i close with
              | none =>
                  simp only [hutf]
                  rw [hlenDoc]
                  have hfail := sd_refusalDenotes_fail_sawHigh (s := s)
                    (r := .badUtf8) (off := s.n) (by omega)
                  simpa [sinkReasonOfModel] using hfail
              | some pk =>
                  obtain ⟨cp, k⟩ := pk
                  simp only [hutf]
                  have hforward := ModelFused.utf8Step_forward hutf
                  have hik : i + k ≤ close := hforward.1
                  have hk0 : k ≠ 0 := hforward.2.1
                  have hfuelNext : close - (i + k) < fuel := by
                    by_cases hle : i + k ≤ close
                    · have : close - i ≤ fuel := by omega
                      have hkpos : 1 ≤ k := by omega
                      omega
                    · omega
                  have hasc' : true = false →
                      ∀ j, bodyStart ≤ j → j < i + k →
                        (parserDocByte s j).toNat < 0x80 := by
                    intro h; cases h
                  have hrec := ih s (i + k) (o + 1) (Nat.max maxchar cp)
                    true (codes ++ [cp]) hinv hq hbody
                    (by omega) hclose hfuelNext hasc'
                  have happ : ∀ suffix : List Nat,
                      (codes ++ [cp]) ++ suffix =
                        codes ++ (cp :: suffix) := by
                    intro suffix
                    simp [List.append_assoc]
                  exact sd_staged_prepend_hrec (S := S)
                    (effects := effects) (s := s) (q := q)
                    (bodyStart := bodyStart) (close := close)
                    (fuel := fuel) (next := i + k) (o' := o + 1)
                    (max' := Nat.max maxchar cp) (rawHigh' := true)
                    (codes := codes) (codes' := codes ++ [cp])
                    (cp := cp) happ hrec


private theorem sd_newAscii_ok_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {o : ObjId}
    (hinv : ParserInv S s) (h : effects.newAscii s bytes = .ok (s', o)) :
    ∃ st : PyStr,
      CellIs s'.snk.base.refs.inv o (.str st) ∧
      st.kind = .ascii ∧ st.codePoints = bytes.map (fun b => b.toNat) ∧
      ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
      s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
      s'.keyCache = s.keyCache ∧ s'.cacheOn = s.cacheOn ∧
      s'.snk.base.frames = s.snk.base.frames := by
  have hok := heff.newAscii_ok hinv h
  unfold ParserNewAsciiStringOk at hok
  rcases hok with ⟨r, out, st, hsucc, hr, hkind, hlen, hcps, hbound,
    hcell, hms, himg, hinv', hi, href, hsaw, hkc, hco, hfr, hrecv⟩
  rcases himg with ⟨cell, h0, hov, hwf, hcells, hdoc, hn, hstore, hcont⟩
  exact ⟨st, hcell, hkind, hcps, hinv', hdoc, hn, hi, href, hsaw, hkc,
    hco, hfr⟩

private theorem sd_newUnicodeKnown_ok_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {bytes : List UInt8} {nchars maxchar : Nat}
    {o : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newUnicodeKnown s bytes nchars maxchar = .ok (s', o)) :
    ∃ (st : PyStr) (cs : List Nat),
      CellIs s'.snk.base.refs.inv o (.str st) ∧
      st.codePoints = cs ∧
      ModelFused.decodeBody (ByteString.literal bytes) 0 bytes.length =
        some cs ∧
      ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
      s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
      s'.keyCache = s.keyCache ∧ s'.cacheOn = s.cacheOn ∧
      s'.snk.base.frames = s.snk.base.frames := by
  have hok := heff.newUnicodeKnown_ok hinv h
  unfold ParserNewUnicodeKnownOk at hok
  rcases hok with ⟨r, out, st, cs, hsucc, hr, hdec, hlen, hmax, hmaxle,
    hbound, hkind, hcps, hcpslen, hcell, hms, himg, hinv', hi, href,
    hsaw, hkc, hco, hfr, hrecv⟩
  rcases himg with ⟨cell, h0, hov, hwf, hcells, hdoc, hn, hstore, hcont⟩
  exact ⟨st, cs, hcell, hcps, hdec, hinv', hdoc, hn, hi, href, hsaw, hkc,
    hco, hfr⟩

private theorem sd_newUnicodeFromCodes_ok_full {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {codes : List Nat} {nchars maxchar : Nat}
    {o : ObjId}
    (hinv : ParserInv S s)
    (h : effects.newUnicodeFromCodes s codes nchars maxchar =
      .ok (s', o)) :
    ∃ st : PyStr,
      CellIs s'.snk.base.refs.inv o (.str st) ∧
      st.codePoints = codes ∧
      ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
      s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
      s'.keyCache = s.keyCache ∧ s'.cacheOn = s.cacheOn ∧
      s'.snk.base.frames = s.snk.base.frames := by
  have hok := heff.newUnicodeFromCodes_ok hinv h
  unfold ParserNewUnicodeFromCodesOk at hok
  rcases hok with ⟨codesPtr, mCode, r, out, st, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, himg, h17, h18, h19,
    h20, h21, h22, h23, hrecv⟩
  rcases himg with ⟨cell, h0, hov, hwf, hcells, hdoc, hn, hstore, hcont⟩
  exact ⟨st, h14, h6, h17, hdoc, hn, h18, h19, h20, h21, h22, h23⟩

private theorem sd_pushBuilt_ok_ok {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {o : ObjId}
    (hinv : ParserInv S s)
    (hpre : o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤
        s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids)
    (h : effects.pushBuilt s (.ok o) = (s', .ok ())) :
    ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
    s'.snk.base.frames = s.snk.base.frames ∧
    ParserRootSlot s'.snk (some o) ∧
    s'.snk.base.refs.inv = s.snk.base.refs.inv ∧
    s'.snk.base.pending = s.snk.base.pending := by
  have hs := heff.pushBuilt_spec hinv (by
    intro o' ho'
    injection ho' with hEq
    subst hEq
    exact hpre) h
  obtain ⟨hPin, hdoc, hn, hi, href, hsaw, hco, hk, hlk, hOk, hErrB,
    hErr, hHeapOk, hHeapE, hOwnOk, hOwnE⟩ := hs
  have hkOk := hOk o rfl rfl
  obtain ⟨hpend, hfrm, hrref, hslack, hkc, hinvEq, hrootSlot, hstack,
    hroot⟩ := hkOk
  exact ⟨hPin, hdoc, hn, hi, href, hsaw, hco, hk, hfrm, hrootSlot,
    hinvEq, hpend⟩

private theorem sd_pushBuilt_ok_err {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {o : ObjId} {err : Fail}
    (hinv : ParserInv S s)
    (hpre : o ∉ s.snk.base.refs.inv.errRefs ∧
      s.snk.trackedOccurs o + 1 ≤
        s.snk.base.refs.inv.owned.occurs o ∧
      o ∉ s.keyCache.ids)
    (h : effects.pushBuilt s (.ok o) = (s', .error err)) :
    err = .noMemory ∧ ParserInv S s' ∧
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
    s'.mem = s.mem ∧ s'.snk.base.frames = s.snk.base.frames ∧
    s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
    s'.snk.base.refs.root = s.snk.base.refs.root := by
  have hs := heff.pushBuilt_spec hinv (by
    intro o' ho'
    injection ho' with hEq
    subst hEq
    exact hpre) h
  obtain ⟨hPin, hdoc, hn, hi, href, hsaw, hco, hk, hlk, hOk, hErrB,
    hErr, hHeapOk, hHeapE, hOwnOk, hOwnE⟩ := hs
  have hge := hErr err rfl
  obtain ⟨heq, hmem, hfr, hstack, hroot⟩ := hge
  exact ⟨heq, hPin, hdoc, hn, hi, href, hsaw, hco, hk, hmem, hfr,
    hstack, hroot⟩

private theorem sd_pushBuilt_error_ok {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {f : Fail}
    (hinv : ParserInv S s)
    (h : effects.pushBuilt s (.error f) = (s', .ok ())) :
    ParserInv S s' ∧ s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
    ParserRootSlot s'.snk none ∧ s'.snk.base.pending ≠ none ∧
    HeapObjPres s s' := by
  have hs := heff.pushBuilt_spec hinv (by
    intro o' ho'
    cases ho') h
  obtain ⟨hPin, hdoc, hn, hi, href, hsaw, hco, hk, hlk, hOk, hErrB,
    hErr, hHeapOk, hHeapE, hOwnOk, hOwnE⟩ := hs
  have hkErr := hErrB f rfl rfl
  obtain ⟨hpend, hrootSlot, hmark, hstack, hroot⟩ := hkErr
  have hHeap := hHeapE f rfl
  exact ⟨hPin, hdoc, hn, hi, href, hsaw, hco, hk, hrootSlot, hpend,
    hHeap⟩

private theorem sd_pushBuilt_error_err {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s' : ParserState} {f err : Fail}
    (hinv : ParserInv S s)
    (h : effects.pushBuilt s (.error f) = (s', .error err)) :
    err = .noMemory ∧ ParserInv S s' ∧
    s'.doc = s.doc ∧ s'.n = s.n ∧ s'.i = s.i ∧
    s'.refusal = s.refusal ∧ s'.sawHigh = s.sawHigh ∧
    s'.cacheOn = s.cacheOn ∧ s'.keyCache = s.keyCache ∧
    s'.mem = s.mem ∧ s'.snk.base.frames = s.snk.base.frames ∧
    s'.snk.base.refs.stack = s.snk.base.refs.stack ∧
    s'.snk.base.refs.root = s.snk.base.refs.root ∧
    HeapObjPres s s' := by
  have hs := heff.pushBuilt_spec hinv (by
    intro o' ho'
    cases ho') h
  obtain ⟨hPin, hdoc, hn, hi, href, hsaw, hco, hk, hlk, hOk, hErrB,
    hErr, hHeapOk, hHeapE, hOwnOk, hOwnE⟩ := hs
  have hge := hErr err rfl
  obtain ⟨heq, hmem, hfr, hstack, hroot⟩ := hge
  have hHeap := hHeapE f rfl
  exact ⟨heq, hPin, hdoc, hn, hi, href, hsaw, hco, hk, hmem, hfr,
    hstack, hroot, hHeap⟩

private theorem sd_stringAt_some_eq {bs : Bytes} {q close : Nat}
    (hfind : ModelFused.findClose bs q = some close) :
    ModelFused.stringAt bs q =
      (if ModelFused.hasSpecial bs (q + 1) close then
        match ModelFused.decodeEscaped bs q (q + 1) close with
        | .done cs => .done ⟨.string cs, close + 1, by
            have hge : q + 1 ≤ close :=
              ModelFused.findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close (by
                simpa [ModelFused.findClose] using hfind)
            omega⟩
        | .bad r => .bad r
        | .depth o => .depth o
        | .exhausted => .exhausted
      else
        match ModelFused.decodeBody bs (q + 1) close with
        | none => .bad ⟨.badUtf8, bs.length⟩
        | some cs =>
            match ModelFused.bodyNonchar bs (q + 1) close with
            | some k => .bad ⟨.noncharacter, k⟩
            | none => .done ⟨.string cs, close + 1, by
                have hge : q + 1 ≤ close :=
                  ModelFused.findCloseFrom_ge (bs.drop (q + 1)).toList (q + 1) close (by
                    simpa [ModelFused.findClose] using hfind)
                omega⟩) := by
  unfold ModelFused.stringAt
  split
  · rename_i hnone
    rw [hfind] at hnone
    cases hnone
  · rename_i close' hclose'
    rw [hfind] at hclose'
    have hc : close' = close := (Option.some.inj hclose').symm
    subst hc
    rfl

private theorem sd_stagedFinish_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s sF : ParserState} {o maxchar close : Nat} {cs : List Nat}
    {cacheKeys : Bool}
    (hinv : ParserInv S s) (hinvF : ParserInv S sF)
    (hsFdoc : sF.doc = s.doc) (hsFn : sF.n = s.n) (hsFi : sF.i = s.i)
    (hsFref : sF.refusal = s.refusal) (hsFco : sF.cacheOn = s.cacheOn)
    (hsFkc : sF.keyCache = s.keyCache)
    (hsFhigh : s.sawHigh = true → sF.sawHigh = true)
    (hcl : close + 1 ≤ s.n)
    {p : ModelFused.Parsed s.i}
    (hstringAt : ModelFused.stringAt s.doc s.i = .done p)
    (hpval : p.value = .string cs) (hpnext : p.next = close + 1)
    (r : ScanOutcome ParserState)
    (hfin : stagedFinish effects sF cs o maxchar close = r) :
    ParseStringOutcomeDenotes S s cacheKeys r
      (ModelFused.stringAt s.doc s.i) := by
  rw [hstringAt]
  rw [← hfin]
  unfold ParseStringOutcomeDenotes stagedFinish
  dsimp only
  cases hnew : effects.newUnicodeFromCodes sF cs o maxchar with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt sF (.error f) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              obtain ⟨hf2, hPin2, hdoc2, hn2, hi2, href2, hsaw2, hco2,
                hkc2, hmem2, hfrm2, hstack2, hroot2, hheap2⟩ :=
                sd_pushBuilt_error_err heff hinvF hpb
              subst f2
              dsimp only
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hi2, hsFi]
              · rw [hdoc2, hsFdoc]
              · rw [hn2, hsFn]
              · rw [href2, hsFref]
              · rw [hco2, hsFco]
              · intro hck
                rw [hkc2, hsFkc]
              · exact hPin2
          | ok u =>
              cases u
              obtain ⟨hPin2, hdoc2, hn2, hi2, href2, hsaw2, hco2, hkc2,
                hrootSlot, hpend, hheap2⟩ :=
                sd_pushBuilt_error_ok heff hinvF hpb
              dsimp only
              refine ⟨⟨cs, hpval⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                ?_⟩
              · rw [hpnext]
              · intro hs
                rw [show ({ s2 with i := close + 1 } : ParserState).sawHigh =
                    s2.sawHigh from rfl, hsaw2]
                exact hsFhigh hs
              · rw [hdoc2, hsFdoc]
              · rw [hn2, hsFn]
              · rw [href2, hsFref]
              · rw [hco2, hsFco]
              · intro hck
                rw [hkc2, hsFkc]
              · apply parserInv_set_i hPin2
                rw [hn2, hsFn]
                exact hcl
              · refine ⟨none, ?_, Or.inr ?_⟩
                · show ParserRootSlot s2.snk none
                  exact hrootSlot
                · show ParserNullPlaceholder s2.snk none
                  exact ⟨rfl, by simpa using hpend⟩
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      dsimp only
      obtain ⟨st, hcell, hcp, hinv1, hdoc1, hn1, hi1, href1, hsaw1,
        hkc1, hco1, hfr1⟩ :=
        sd_newUnicodeFromCodes_ok_full heff hinvF hnew
      obtain ⟨_, _, hpre, hfresh⟩ :=
        newUnicodeFromCodes_ok_facts heff hinvF hnew
      have hpreErr : obj ∉ s1.snk.base.refs.inv.errRefs := hpre.1
      have hpreTrack : s1.snk.trackedOccurs obj + 1 ≤
          s1.snk.base.refs.inv.owned.occurs obj := hpre.2.1
      have hpreIds : obj ∉ s1.keyCache.ids := hpre.2.2
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              obtain ⟨hf2, hPin2, hdoc2, hn2, hi2, href2, hsaw2, hco2,
                hkc2, hmem2, hfrm2, hstack2, hroot2⟩ :=
                sd_pushBuilt_ok_err heff hinv1
                  ⟨hpreErr, hpreTrack, hpreIds⟩ hpb
              subst f2
              dsimp only
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hi2, hi1, hsFi]
              · rw [hdoc2, hdoc1, hsFdoc]
              · rw [hn2, hn1, hsFn]
              · rw [href2, href1, hsFref]
              · rw [hco2, hco1, hsFco]
              · intro hck
                rw [hkc2, hkc1, hsFkc]
              · exact hPin2
          | ok u =>
              cases u
              obtain ⟨hPin2, hdoc2, hn2, hi2, href2, hsaw2, hco2, hkc2,
                hfrm2, hrootSlot, hinvEq, hpend2⟩ :=
                sd_pushBuilt_ok_ok heff hinv1
                  ⟨hpreErr, hpreTrack, hpreIds⟩ hpb
              dsimp only
              refine ⟨⟨cs, hpval⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                ?_⟩
              · rw [hpnext]
              · intro hs
                rw [show ({ s2 with i := close + 1 } : ParserState).sawHigh =
                    s2.sawHigh from rfl, hsaw2, hsaw1]
                exact hsFhigh hs
              · rw [hdoc2, hdoc1, hsFdoc]
              · rw [hn2, hn1, hsFn]
              · rw [href2, href1, hsFref]
              · rw [hco2, hco1, hsFco]
              · intro hck
                rw [hkc2, hkc1, hsFkc]
              · apply parserInv_set_i hPin2
                rw [hn2, hn1, hsFn]
                exact hcl
              · refine ⟨some obj, ?_, Or.inl ?_⟩
                · show ParserRootSlot s2.snk (some obj)
                  exact hrootSlot
                · show ParserValueDenotes S s2.mem s2.snk (some obj) p.value
                  rw [hpval]
                  refine ParserValueDenotes.string obj st cs ?_ hcp
                  show CellIs s2.snk.base.refs.inv obj (.str st)
                  rw [hinvEq]
                  exact hcell

private theorem sd_decodeEscapedFrom_extra (bs : Bytes) (q close : Nat) :
    ∀ (d i extra : Nat), close - i = d →
      ModelFused.decodeEscapedFrom bs q close i (close - i + extra) =
      ModelFused.decodeEscapedFrom bs q close i (close - i) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
      intro i extra hd
      by_cases hge : i ≥ close
      · rw [ModelFused.decodeEscapedFrom_ge hge,
          ModelFused.decodeEscapedFrom_ge hge]
      · cases extra with
        | zero => rfl
        | succ e =>
            have hdpos : 0 < close - i := by omega
            obtain ⟨d0, hd0⟩ : ∃ d0, close - i = d0 + 1 :=
              ⟨close - i - 1, by omega⟩
            rw [hd0]
            rw [show (d0 + 1) + (e + 1) = (d0 + e + 1) + 1 by omega]
            conv => lhs; rw [ModelFused.decodeEscapedFrom]
            conv => rhs; rw [ModelFused.decodeEscapedFrom]
            simp only [if_neg hge]
            generalize hb : bs[i]? = ob
            cases ob with
            | none => simp only [hb]
            | some c =>
                simp only [hb]
                by_cases hctl : c < 0x20
                · simp only [if_pos hctl]
                · simp only [if_neg hctl]
                  by_cases hbs : c = 0x5C
                  · simp only [if_pos hbs]
                    generalize hx : bs[i + 1]? = ox
                    cases ox with
                    | none => simp only [hx]
                    | some ee =>
                        simp only [hx]
                        generalize hele : ModelFused.escapeAt bs q i ee = oe
                        cases oe with
                        | bad r => simp only [hele]
                        | depth o => simp only [hele]
                        | exhausted => simp only [hele]
                        | done p =>
                            obtain ⟨cp, next⟩ := p
                            simp only [hele]
                            by_cases hnge : next ≥ close
                            · rw [ModelFused.decodeEscapedFrom_ge hnge,
                                ModelFused.decodeEscapedFrom_ge hnge]
                            · have hnext_lt : next < close := by omega
                              have hnext_gt : i < next := by
                                have := ModelFused.escapeAt_next_ge hele
                                omega
                              have hdnext : close - next < d := by omega
                              have hle1 : close - next ≤ d0 + e + 1 := by omega
                              have hle2 : close - next ≤ d0 := by omega
                              have hrec1 := ih (close - next) hdnext next
                                (d0 + e + 1 - (close - next)) rfl
                              have hrec2 := ih (close - next) hdnext next
                                (d0 - (close - next)) rfl
                              have hf1 : close - next +
                                  (d0 + e + 1 - (close - next)) =
                                  d0 + e + 1 := by omega
                              have hf2 : close - next +
                                  (d0 - (close - next)) = d0 := by omega
                              rw [← hf1, hrec1, ← hf2, hrec2]
                  · simp only [if_neg hbs]
                    by_cases h80 : c < 0x80
                    · simp only [if_pos h80]
                      have hdnext : close - (i + 1) < d := by omega
                      have hle1 : close - (i + 1) ≤ d0 + e + 1 := by omega
                      have hle2 : close - (i + 1) ≤ d0 := by omega
                      have hrec1 := ih (close - (i + 1)) hdnext (i + 1)
                        (d0 + e + 1 - (close - (i + 1))) rfl
                      have hrec2 := ih (close - (i + 1)) hdnext (i + 1)
                        (d0 - (close - (i + 1))) rfl
                      have hf1 : close - (i + 1) +
                          (d0 + e + 1 - (close - (i + 1))) =
                          d0 + e + 1 := by omega
                      have hf2 : close - (i + 1) +
                          (d0 - (close - (i + 1))) = d0 := by omega
                      rw [← hf1, hrec1, ← hf2, hrec2]
                    · simp only [if_neg h80]
                      generalize hu : ModelFused.utf8Step bs i close = ou
                      cases ou with
                      | none => simp only [hu]
                      | some pk =>
                          obtain ⟨cp, k⟩ := pk
                          simp only [hu]
                          have hforward := ModelFused.utf8Step_forward hu
                          have hik : i + k ≤ close := hforward.1
                          have hk0 : k ≠ 0 := hforward.2.1
                          have hdnext : close - (i + k) < d := by omega
                          have hle1 : close - (i + k) ≤ d0 + e + 1 := by omega
                          have hle2 : close - (i + k) ≤ d0 := by omega
                          have hrec1 := ih (close - (i + k)) hdnext (i + k)
                            (d0 + e + 1 - (close - (i + k))) rfl
                          have hrec2 := ih (close - (i + k)) hdnext (i + k)
                            (d0 - (close - (i + k))) rfl
                          have hf1 : close - (i + k) +
                              (d0 + e + 1 - (close - (i + k))) =
                              d0 + e + 1 := by omega
                          have hf2 : close - (i + k) +
                              (d0 - (close - (i + k))) = d0 := by omega
                          rw [← hf1, hrec1, ← hf2, hrec2]

private theorem sd_step_map_ne_depth {α β : Type} (f : α → β)
    {s : ModelFused.Step α} {o : Nat} (h : s ≠ .depth o) :
    ModelFused.Step.map f s ≠ .depth o := by
  intro hh
  cases s with
  | done a => simp [ModelFused.Step.map] at hh
  | bad r => simp [ModelFused.Step.map] at hh
  | depth o' => exact h (by simpa [ModelFused.Step.map] using hh)
  | exhausted => simp [ModelFused.Step.map] at hh

private theorem sd_hex4At_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k cp idx : Nat), ModelFused.hex4At bs q qpos k cp idx ≠ .depth o := by
  intro k
  induction k with
  | zero =>
      intro cp idx h
      unfold ModelFused.hex4At at h
      cases h
  | succ k ih =>
      intro cp idx h
      unfold ModelFused.hex4At at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

private theorem sd_hex4LowAt_ne_depth (bs : Bytes) (q qpos : Nat) (o : Nat) :
    ∀ (k lo idx : Nat), ModelFused.hex4LowAt bs q qpos k lo idx ≠ .depth o := by
  intro k
  induction k with
  | zero =>
      intro lo idx h
      unfold ModelFused.hex4LowAt at h
      cases h
  | succ k ih =>
      intro lo idx h
      unfold ModelFused.hex4LowAt at h
      split at h
      · split at h
        · exact ih _ _ h
        · cases h
      · cases h

private theorem sd_escapeAt_ne_depth (bs : Bytes) (q qpos : Nat) (e : UInt8)
    (o : Nat) : ModelFused.escapeAt bs q qpos e ≠ .depth o := by
  intro h
  unfold ModelFused.escapeAt at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · try dsimp only at h
                    split at h
                    · split at h
                      · try dsimp only at h
                        split at h
                        · cases h
                        · cases h
                      · cases h
                    · cases h
                    · exact absurd (by assumption)
                        (sd_hex4LowAt_ne_depth bs q qpos _ 4 0 _)
                    · cases h
        · split at h
          · cases h
          · cases h
      · cases h
      · exact absurd (by assumption)
          (sd_hex4At_ne_depth bs q qpos _ 4 0 (qpos + 2))
      · cases h
    · cases h

private theorem sd_decodeEscapedFrom_ne_depth (bs : Bytes) (q close : Nat)
    (o : Nat) : ∀ (i fuel : Nat),
      ModelFused.decodeEscapedFrom bs q close i fuel ≠ .depth o := by
  intro i fuel
  induction fuel generalizing i with
  | zero =>
      intro h
      unfold ModelFused.decodeEscapedFrom at h
      split at h
      · cases h
      · cases h
  | succ fuel ih =>
      intro h
      unfold ModelFused.decodeEscapedFrom at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · exact sd_step_map_ne_depth _ (ih _) h
                · cases h
                · exact absurd (by assumption)
                    (sd_escapeAt_ne_depth bs q i _ _)
                · cases h
            · split at h
              · exact sd_step_map_ne_depth _ (ih (i + 1)) h
              · split at h
                · exact sd_step_map_ne_depth _ (ih _) h
                · cases h

private theorem sd_decodeEscaped_ne_depth (bs : Bytes) (q bodyStart close : Nat)
    (o : Nat) : ModelFused.decodeEscaped bs q bodyStart close ≠ .depth o := by
  intro h
  unfold ModelFused.decodeEscaped at h
  split at h
  · split at h
    · cases h
    · cases h
  · cases h
  · rename_i _st o' hd
    exact absurd hd
      (sd_decodeEscapedFrom_ne_depth bs q close o' bodyStart (close - bodyStart))
  · cases h

private theorem sd_stringAt_ne_depth (bs : Bytes) (q : Nat) (o : Nat) :
    ModelFused.stringAt bs q ≠ .depth o := by
  intro h
  unfold ModelFused.stringAt at h
  split at h
  · cases h
  · rename_i close hclose
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h
      · exact absurd (by assumption)
          (sd_decodeEscaped_ne_depth bs q (q + 1) close _)
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h

private theorem sd_stagedRun_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s s0 : ParserState} {q bodyStart close : Nat} {cacheKeys : Bool}
    (hinvS : ParserInv S s) (hinv0 : ParserInv S s0)
    (hs0doc : s0.doc = s.doc) (hs0n : s0.n = s.n) (hs0i : s0.i = s.i)
    (hs0ref : s0.refusal = s.refusal) (hs0co : s0.cacheOn = s.cacheOn)
    (hs0kc : s0.keyCache = s.keyCache) (hs0high : s0.sawHigh = s.sawHigh)
    (hq : q = s.i) (hbodyStart : bodyStart = q + 1)
    (hfind : ModelFused.findClose s.doc q = some close)
    (hspecial : ModelFused.hasSpecial s.doc bodyStart close = true)
    (r : ScanOutcome ParserState)
    (hr : stagedDecodeAux effects q bodyStart close (s.n + 1) s0 bodyStart
        0 0 false [] = r) :
    ParseStringOutcomeDenotes S s cacheKeys r
      (ModelFused.stringAt s.doc s.i) := by
  have hfindFrom : ModelFused.findCloseFrom (s.doc.drop (q + 1)).toList
      (q + 1) = some close := by
    simpa [ModelFused.findClose] using hfind
  have hq1le : q + 1 ≤ close :=
    ModelFused.findCloseFrom_ge (s.doc.drop (q + 1)).toList (q + 1)
      close hfindFrom
  have hbodyle : bodyStart ≤ close := by omega
  have hclt : close < s.doc.length :=
    ModelFused.findCloseFrom_close_lt hfindFrom
  have hdoclen : s.doc.length = s.n := by
    rw [ByteString.length_eq_size]
    exact hinvS.docShape.symm
  have hcloseN : close ≤ s.n := by omega
  have hcl : close + 1 ≤ s.n := by omega
  have hq0 : q = s0.i := by rw [hs0i]; exact hq
  have hfindS : ModelFused.findClose s.doc s.i = some close := by
    rw [← hq]
    exact hfind
  have hsi : s.i + 1 = bodyStart := by omega
  have hspecialS : ModelFused.hasSpecial s.doc (s.i + 1) close = true := by
    rw [hsi]
    exact hspecial
  have hgeS : s.i + 1 ≤ close := by omega
  have hrun := sd_stagedDecodeAux_matches (S := S) (effects := effects)
    q bodyStart close (s.n + 1) s0 bodyStart 0 0 false []
    hinv0 hq0 hbodyle (by omega) (by rwa [hs0n]) (by omega)
    (by intro _ j hj hjlt; omega)
  rw [← hr]
  have hextraC (ex : Nat) (hEq : close - bodyStart + ex = s.n + 1) :
      ModelFused.decodeEscapedFrom s0.doc q close bodyStart
        (close - bodyStart) =
      ModelFused.decodeEscapedFrom s0.doc q close bodyStart (s.n + 1) := by
    have h := sd_decodeEscapedFrom_extra s0.doc q close
      (close - bodyStart) bodyStart ex rfl
    rw [hEq] at h
    exact h.symm
  have hEqExtra : close - bodyStart + ((s.n + 1) - (close - bodyStart)) =
      s.n + 1 := by omega
  cases hfromN : ModelFused.decodeEscapedFrom s0.doc q close bodyStart
      (s.n + 1) with
  | depth o =>
      exact False.elim (sd_decodeEscapedFrom_ne_depth s0.doc q close o
        bodyStart (s.n + 1) hfromN)
  | exhausted =>
      exact False.elim (ModelFused.decodeEscapedFrom_ne_exhausted s0.doc q
        close bodyStart (s.n + 1) hfromN)
  | done suffix =>
      rw [hfromN] at hrun
      dsimp only at hrun
      have hfromC : ModelFused.decodeEscapedFrom s0.doc q close bodyStart
          (close - bodyStart) = .done suffix :=
        (hextraC ((s.n + 1) - (close - bodyStart)) hEqExtra).trans hfromN
      cases hbn : ModelFused.bodyNonchar s0.doc bodyStart close with
      | none =>
          have hdecEsc0 : ModelFused.decodeEscaped s0.doc q bodyStart close =
              .done suffix := by
            unfold ModelFused.decodeEscaped
            rw [hfromC, hbn]
          have hdecEscS : ModelFused.decodeEscaped s.doc q bodyStart close =
              .done suffix := by
            simpa [hs0doc] using hdecEsc0
          have hdecEscSi :
              ModelFused.decodeEscaped s.doc s.i (s.i + 1) close =
                .done suffix := by
            rw [hsi, ← hq]
            exact hdecEscS
          let p : ModelFused.Parsed s.i :=
            { value := .string suffix, next := close + 1, consumed := by omega }
          have hstringAt : ModelFused.stringAt s.doc s.i = .done p := by
            rw [sd_stringAt_some_eq hfindS]
            simp [hspecialS, hdecEscSi]
            rfl
          have hrun' : sd_finishDenotes effects s0 bodyStart close suffix
              (stagedDecodeAux effects q bodyStart close (s.n + 1) s0
                bodyStart 0 0 false []) := by
            simpa using hrun
          rcases hrun' with ⟨_, hfin⟩ | ⟨k, hksome, _⟩
          · rcases hfin with ⟨o', max', heq⟩ | ⟨o', max', heq⟩
            · exact sd_stagedFinish_denotes (effects := effects) heff
                hinvS hinv0 hs0doc hs0n hs0i hs0ref hs0co hs0kc
                (by intro hs; rw [hs0high]; exact hs)
                hcl hstringAt rfl rfl (stagedDecodeAux effects q bodyStart
                  close (s.n + 1) s0 bodyStart 0 0 false []) heq.symm
            · let sF : ParserState := { s0 with sawHigh := true }
              have hinvF : ParserInv S sF :=
                parserInv_set_sawHigh (S := S) hinv0
              have hsFdoc : sF.doc = s.doc := by simpa [sF] using hs0doc
              have hsFn : sF.n = s.n := by simpa [sF] using hs0n
              have hsFi : sF.i = s.i := by simpa [sF] using hs0i
              have hsFref : sF.refusal = s.refusal := by
                simpa [sF] using hs0ref
              have hsFco : sF.cacheOn = s.cacheOn := by
                simpa [sF] using hs0co
              have hsFkc : sF.keyCache = s.keyCache := by
                simpa [sF] using hs0kc
              have hsFhigh : s.sawHigh = true → sF.sawHigh = true := by
                intro _
                rfl
              exact sd_stagedFinish_denotes (effects := effects) heff
                hinvS hinvF hsFdoc hsFn hsFi hsFref hsFco hsFkc hsFhigh
                hcl hstringAt rfl rfl (stagedDecodeAux effects q bodyStart
                  close (s.n + 1) s0 bodyStart 0 0 false []) heq.symm
          · rw [hbn] at hksome
            cases hksome
      | some k =>
          have hdecEsc0 : ModelFused.decodeEscaped s0.doc q bodyStart close =
              .bad ⟨.noncharacter, k⟩ := by
            unfold ModelFused.decodeEscaped
            rw [hfromC, hbn]
          have hdecEscS : ModelFused.decodeEscaped s.doc q bodyStart close =
              .bad ⟨.noncharacter, k⟩ := by
            simpa [hs0doc] using hdecEsc0
          have hdecEscSi :
              ModelFused.decodeEscaped s.doc s.i (s.i + 1) close =
                .bad ⟨.noncharacter, k⟩ := by
            rw [hsi, ← hq]
            exact hdecEscS
          have hstringAt : ModelFused.stringAt s.doc s.i =
              .bad ⟨.noncharacter, k⟩ := by
            rw [sd_stringAt_some_eq hfindS]
            simp [hspecialS, hdecEscSi]
          have hrun' : sd_finishDenotes effects s0 bodyStart close suffix
              (stagedDecodeAux effects q bodyStart close (s.n + 1) s0
                bodyStart 0 0 false []) := by
            simpa using hrun
          have hklt : k < close := cs_bodyNonchar_lt hbn
          have hk : k ≤ s0.n := by omega
          rcases hrun' with ⟨hbn0, hfin⟩ | ⟨k', hksome, hbad⟩
          · rw [hbn] at hbn0
            cases hbn0
          · have hkEq : k' = k := by
              rw [hbn] at hksome
              injection hksome with h
              exact h.symm
            subst k'
            obtain ⟨t, hfailEq, hfailDen⟩ :=
              sd_refusalDenotes_fail_sawHigh (s := s0) (r := .noncharacter)
                (off := k) hk
            obtain ⟨hdenRef, hdenDoc, hdenN, hdenI, hdenCo, hdenKc⟩ :=
              hfailDen
            unfold parserFailOutcome at hbad
            dsimp only at hbad
            have hbad' : stagedDecodeAux effects q bodyStart close
                (s.n + 1) s0 bodyStart 0 0 false [] =
                .error t .refused := by
              rw [hbad]
              simpa [parserFailOutcome, parserFailSource, sinkReasonOfModel] using hfailEq
            rw [hbad']
            unfold ParseStringOutcomeDenotes
            rw [hstringAt]
            dsimp only
            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hdenRef]
              unfold parserRefusalOfModel
              rw [hs0n]
            · rw [hdenDoc, hs0doc]
            · rw [hdenN, hs0n]
            · rw [hdenI, hs0i]
            · rw [hdenCo, hs0co]
            · intro _
              rw [hdenKc, hs0kc]
  | bad rr =>
      rw [hfromN] at hrun
      dsimp only at hrun
      have hfromB : ModelFused.decodeEscapedFrom s0.doc q close bodyStart
          (close - bodyStart) = .bad rr :=
        (hextraC ((s.n + 1) - (close - bodyStart)) hEqExtra).trans hfromN
      have hdecEscS : ModelFused.decodeEscaped s.doc q bodyStart close =
          .bad rr := by
        have h0 : ModelFused.decodeEscaped s0.doc q bodyStart close =
            .bad rr := by
          unfold ModelFused.decodeEscaped
          rw [hfromB]
        simpa [hs0doc] using h0
      have hdecEscSi :
          ModelFused.decodeEscaped s.doc s.i (s.i + 1) close = .bad rr := by
        rw [hsi, ← hq]
        exact hdecEscS
      have hstringAt : ModelFused.stringAt s.doc s.i = .bad rr := by
        rw [sd_stringAt_some_eq hfindS]
        simp [hspecialS, hdecEscSi]
      rcases hrun with ⟨t, hsrc, hden⟩
      obtain ⟨hdenRef, hdenDoc, hdenN, hdenI, hdenCo, hdenKc⟩ := hden
      rw [hsrc]
      unfold ParseStringOutcomeDenotes
      rw [hstringAt]
      dsimp only
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdenRef]
        unfold parserRefusalOfModel
        rw [hs0n]
      · rw [hdenDoc, hs0doc]
      · rw [hdenN, hs0n]
      · rw [hdenI, hs0i]
      · rw [hdenCo, hs0co]
      · intro _
        rw [hdenKc, hs0kc]


/-! ## Outcome-denotation assembly -/

private theorem sd_stringAt_done_or_bad {bs : Bytes} {q : Nat} :
    (∃ p : ModelFused.Parsed q, ModelFused.stringAt bs q = .done p) ∨
      (∃ rr : ModelFused.Refusal, ModelFused.stringAt bs q = .bad rr) := by
  cases h : ModelFused.stringAt bs q with
  | done p => exact Or.inl ⟨p, rfl⟩
  | bad r => exact Or.inr ⟨r, rfl⟩
  | depth o => exact False.elim (sd_stringAt_ne_depth bs q o h)
  | exhausted => exact False.elim (ModelFused.stringAt_ne_exhausted bs q h)

private theorem sd_denotes_ok {S : Singletons} {s t : ParserState}
    {cacheKeys : Bool} {p : ModelFused.Parsed s.i} {cs : List Nat}
    (hpval : p.value = .string cs)
    (hi : t.i = p.next)
    (hsaw : s.sawHigh = true → t.sawHigh = true)
    (hdoc : t.doc = s.doc) (hn : t.n = s.n)
    (href : t.refusal = s.refusal) (hco : t.cacheOn = s.cacheOn)
    (hkc : cacheKeys = false → t.keyCache = s.keyCache)
    (hinv : ParserInv S t)
    (slot : Option ObjId) (hslot : ParserRootSlot t.snk slot)
    (hden : ParserValueDenotes S t.mem t.snk slot p.value ∨
      ParserNullPlaceholder t.snk slot) :
    ParseStringOutcomeDenotes S s cacheKeys (.ok t)
      (ModelFused.Step.done p) := by
  unfold ParseStringOutcomeDenotes
  exact ⟨⟨cs, hpval⟩, hi, hsaw, hdoc, hn, href, hco, hkc, hinv,
    slot, hslot, hden⟩

private theorem sd_denotes_bad_refused {S : Singletons} {s t : ParserState}
    {cacheKeys : Bool} {rr : ModelFused.Refusal}
    (href : t.refusal = parserRefusalOfModel s rr)
    (hdoc : t.doc = s.doc) (hn : t.n = s.n) (hi : t.i = s.i)
    (hco : t.cacheOn = s.cacheOn)
    (hkc : cacheKeys = false → t.keyCache = s.keyCache) :
    ParseStringOutcomeDenotes S s cacheKeys (.error t .refused)
      (ModelFused.Step.bad rr) := by
  unfold ParseStringOutcomeDenotes
  exact ⟨rfl, href, hdoc, hn, hi, hco, hkc⟩

private theorem sd_denotes_noMemory {S : Singletons} {s t : ParserState}
    {cacheKeys : Bool} {e : ScanError}
    (he : e = .noMemory)
    (hi : t.i = s.i) (hdoc : t.doc = s.doc) (hn : t.n = s.n)
    (href : t.refusal = s.refusal) (hco : t.cacheOn = s.cacheOn)
    (hkc : cacheKeys = false → t.keyCache = s.keyCache)
    (hinv : ParserInv S t) :
    ParseStringOutcomeDenotes S s cacheKeys (.error t e)
      (ModelFused.stringAt s.doc s.i) := by
  rcases sd_stringAt_done_or_bad (bs := s.doc) (q := s.i) with
    ⟨p, hp⟩ | ⟨rr, hr⟩
  · rw [hp]
    unfold ParseStringOutcomeDenotes
    simp only [he]
    exact ⟨hi, hdoc, hn, href, hco, hkc, hinv⟩
  · rw [hr]
    unfold ParseStringOutcomeDenotes
    simp only [he]
    exact ⟨hi, hdoc, hn, href, hco, hkc, hinv⟩

private theorem sd_root_transport {st st' : FusedDomState} {slot : Option ObjId}
    (hfrm : st'.base.frames = st.base.frames)
    (hstack : st'.base.refs.stack = st.base.refs.stack)
    (hroot : st'.base.refs.root = st.base.refs.root)
    (h : ParserRootSlot st slot) : ParserRootSlot st' slot :=
  ParserRootSlot.of_eq hfrm hstack hroot h

private theorem sd_pending_transport {s t : ParserState}
    (hp : t.snk.base.pending = s.snk.base.pending) {slot : Option ObjId}
    (h : ParserNullPlaceholder s.snk slot) :
    ParserNullPlaceholder t.snk slot := by
  rcases h with ⟨hslot, hne⟩
  exact ⟨hslot, by rw [hp]; exact hne⟩

private theorem sd_value_transport {S : Singletons} {s t : ParserState}
    {slot : Option ObjId} {v : LeanLLVM.JSON.Value}
    (hheap : HeapObjPres s t)
    (hp : t.snk.base.pending = s.snk.base.pending)
    (hv : ParserValueDenotes S s.mem s.snk slot v) :
    ParserValueDenotes S t.mem t.snk slot v :=
  hv.transport_heap (fun x c hc => hheap x c hc) hp


private theorem findCloseFrom_drop_step_ordinary {bs : ByteString} {j : Nat}
    {c : UInt8} (hget : bs[j]? = some c) (hq : c ≠ 0x22) (hbs : c ≠ 0x5C) :
    ModelFused.findCloseFrom (bs.drop j).toList j =
      ModelFused.findCloseFrom (bs.drop (j + 1)).toList (j + 1) := by
  have h1 := congrArg ByteArray.toList (ByteString.drop_eq_getElem_cons hget)
  rw [ByteString.toList_cons] at h1
  rw [h1]
  exact ModelFused.findCloseFrom_ordinary hq hbs

private theorem findCloseFrom_drop_step_escape {bs : ByteString} {j : Nat}
    {c : UInt8} (hget : bs[j]? = some c) (hbs : c = 0x5C) :
    ModelFused.findCloseFrom (bs.drop j).toList j =
      ModelFused.findCloseFrom (bs.drop (j + 2)).toList (j + 2) := by
  have h1 := congrArg ByteArray.toList (ByteString.drop_eq_getElem_cons hget)
  rw [ByteString.toList_cons] at h1
  rw [hbs] at h1
  have h2 : (bs.drop (j + 2)).toList = ((bs.drop j).toList).drop 2 := by
    rw [← ByteString.drop_drop bs (i := 2) (j := j), ByteString.toList_drop]
  rw [h2, h1]
  generalize hrest : ByteArray.toList (bs.drop (j + 1)) = rest
  cases rest with
  | nil =>
      simp [hrest, ModelFused.findCloseFrom]
  | cons e t =>
      simp [hrest, ModelFused.findCloseFrom_escape]

private theorem findCloseFrom_drop_ordinary_range {bs : ByteString} {a b : Nat}
    (hle : a ≤ b)
    (hord : ∀ j, a ≤ j → j < b → ∃ c, bs[j]? = some c ∧ c ≠ 0x22 ∧ c ≠ 0x5C) :
    ModelFused.findCloseFrom (bs.drop a).toList a =
      ModelFused.findCloseFrom (bs.drop b).toList b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
      have hord' : ∀ j, a ≤ j → j < a + d →
          ∃ c, bs[j]? = some c ∧ c ≠ 0x22 ∧ c ≠ 0x5C :=
        fun j hj hjb => hord j hj (by omega)
      have ih' := ih hord'
      obtain ⟨c, hget', hq, hbs⟩ := hord (a + d) (by omega) (by omega)
      have hEq : a + (d + 1) = a + d + 1 := by omega
      rw [hEq]
      exact ih'.trans (findCloseFrom_drop_step_ordinary hget' hq hbs)

private theorem hasSpecial_eq_true_of_mem {bs : Bytes} {lo hi j : Nat} {b : UInt8}
    (hb : bs[j]? = some b) (hj : lo ≤ j) (hlt : j < hi)
    (h : b = 0x5C ∨ b < 0x20) : hasSpecial bs lo hi = true := by
  cases hsp : hasSpecial bs lo hi with
  | true => rfl
  | false =>
      have hf := hasSpecial_false_byte hsp hj hlt hb
      rcases h with h | h
      · exact absurd h hf.1
      · exact absurd h hf.2

private theorem parserFirstSpecialAux_none_mem :
    ∀ (bs : List UInt8) (k : Nat), parserFirstSpecialAux k bs = none →
      ∀ b ∈ bs, parserSpecialByte b = false := by
  intro bs
  induction bs with
  | nil => intro k h b hb; simp at hb
  | cons a t ih =>
      intro k h b hb
      unfold parserFirstSpecialAux at h
      by_cases ha : parserSpecialByte a = true
      · simp only [if_pos ha] at h
        cases h
      · simp only [if_neg ha] at h
        rcases List.mem_cons.mp hb with hba | hmem
        · rw [hba]
          cases hsp : parserSpecialByte a with
          | false => rfl
          | true => exact absurd hsp ha
        · exact ih (k + 1) h b hmem

private theorem parserFirstSpecialAux_prefix :
    ∀ (bs : List UInt8) (k r : Nat), parserFirstSpecialAux k bs = some r →
      ∀ i : Nat, k ≤ i → i < r → ∀ b, bs[i - k]? = some b →
        parserSpecialByte b = false := by
  intro bs
  induction bs with
  | nil =>
      intro k r h
      simp [parserFirstSpecialAux] at h
  | cons a t ih =>
      intro k r h i hki hir b hb
      unfold parserFirstSpecialAux at h
      by_cases ha : parserSpecialByte a = true
      · simp only [if_pos ha] at h
        injection h with hr
        subst hr
        omega
      · simp only [if_neg ha] at h
        by_cases hik : i = k
        · subst hik
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
          subst hb
          cases hsp : parserSpecialByte a with
          | false => rfl
          | true => exact absurd hsp ha
        · have hik' : k + 1 ≤ i := by omega
          have hidx : i - k = (i - (k + 1)) + 1 := by omega
          rw [hidx, List.getElem?_cons_succ] at hb
          exact ih (k + 1) r h i hik' hir b hb

private theorem parserFirstSpecialAux_some_special :
    ∀ (bs : List UInt8) (k r : Nat), parserFirstSpecialAux k bs = some r →
      ∀ b, bs[r - k]? = some b → parserSpecialByte b = true := by
  intro bs
  induction bs with
  | nil =>
      intro k r h
      simp [parserFirstSpecialAux] at h
  | cons a t ih =>
      intro k r h b hb
      unfold parserFirstSpecialAux at h
      by_cases ha : parserSpecialByte a = true
      · simp only [if_pos ha] at h
        injection h with hr
        subst hr
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        exact ha
      · simp only [if_neg ha] at h
        have hidx : r - k = (r - (k + 1)) + 1 := by
          have hge := (parserFirstSpecialAux_lt t (k + 1) r h).1
          omega
        rw [hidx, List.getElem?_cons_succ] at hb
        exact ih (k + 1) r h b hb

private theorem parserFirstSpecial?_none_mem {bs : List UInt8}
    (h : parserFirstSpecial? bs = none) : ∀ b ∈ bs, parserSpecialByte b = false := by
  have h' : parserFirstSpecialAux 0 bs = none := by simpa [parserFirstSpecial?] using h
  intro b hb
  exact parserFirstSpecialAux_none_mem bs 0 h' b hb

private theorem parserFirstSpecial?_prefix {bs : List UInt8} {k : Nat}
    (h : parserFirstSpecial? bs = some k) :
    ∀ i : Nat, i < k → ∀ b, bs[i]? = some b → parserSpecialByte b = false := by
  have h' : parserFirstSpecialAux 0 bs = some k := by simpa [parserFirstSpecial?] using h
  intro i hi b hb
  have := parserFirstSpecialAux_prefix bs 0 k h' i (Nat.zero_le _) hi b hb
  simpa using this

private theorem parserFirstSpecial?_some_special {bs : List UInt8} {k : Nat}
    (h : parserFirstSpecial? bs = some k) :
    ∃ b, bs[k]? = some b ∧ parserSpecialByte b = true := by
  have h' : parserFirstSpecialAux 0 bs = some k := by simpa [parserFirstSpecial?] using h
  have hk := parserFirstSpecial?_lt h
  obtain ⟨b, hb⟩ : ∃ b, bs[k]? = some b :=
    ⟨bs[k], by rw [List.getElem?_eq_getElem hk]⟩
  exact ⟨b, hb, parserFirstSpecialAux_some_special bs 0 k h' b (by simpa using hb)⟩


private theorem findCloseFrom_drop_quote {bs : ByteString} {j : Nat}
    {c : UInt8} (hget : bs[j]? = some c) (hc : c = 0x22) :
    ModelFused.findCloseFrom (bs.drop j).toList j = some j := by
  have h1 := congrArg ByteArray.toList (ByteString.drop_eq_getElem_cons hget)
  rw [ByteString.toList_cons] at h1
  rw [h1, hc]
  exact ModelFused.findCloseFrom_quote

private def ScanInv (s : ParserState) (q j : Nat)
    (special high : Bool) : Prop :=
  ModelFused.findClose s.doc q =
    ModelFused.findCloseFrom (s.doc.drop j).toList j ∧
  (special = false → ∀ k, q + 1 ≤ k → k < j →
    parserSpecialByte (parserDocByte s k) = false) ∧
  (special = false → high = false → ∀ k, q + 1 ≤ k → k < j →
    (parserDocByte s k).toNat < 0x80) ∧
  (special = true → ∃ k, q + 1 ≤ k ∧ k < j ∧
    (parserDocByte s k = 0x5C ∨ parserDocByte s k < 0x20))

private theorem scanInv_init (s : ParserState) (q : Nat) :
    ScanInv s q (q + 1) false false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · intro _ k hk1 hk2; omega
  · intro _ _ k hk1 hk2; omega
  · intro h; cases h

private theorem parserSpecialByte_false_iff {b : UInt8}
    (h : parserSpecialByte b = false) : b ≠ 0x22 ∧ b ≠ 0x5C ∧ ¬ b < 0x20 := by
  unfold parserSpecialByte at h
  simp only [decide_eq_false_iff_not, not_or] at h
  exact h

private theorem parserSpecialByte_false_of {b : UInt8}
    (hq : b ≠ 0x22) (hbs : b ≠ 0x5C) (hctl : ¬ b < 0x20) :
    parserSpecialByte b = false := by
  unfold parserSpecialByte
  apply decide_eq_false_iff_not.mpr
  rintro (h | h | h)
  · exact hq h
  · exact hbs h
  · exact hctl h

private theorem hasSpecialFrom_eq_false_of_all : ∀ l : List UInt8,
    (∀ b ∈ l, parserSpecialByte b = false) → hasSpecialFrom l = false := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
      intro h
      have ha := h a (by simp)
      have ht : ∀ b ∈ t, parserSpecialByte b = false :=
        fun b hb => h b (by simp [hb])
      have hp := parserSpecialByte_false_iff ha
      have htail := ih ht
      simp [hasSpecialFrom, hp.1, hp.2.1, hp.2.2, htail]

private theorem hasSpecial_eq_false_of_byte {bs : Bytes} {lo hi : Nat}
    (h : ∀ j, lo ≤ j → j < hi → ∀ b, bs[j]? = some b →
      parserSpecialByte b = false) :
    hasSpecial bs lo hi = false := by
  unfold hasSpecial
  apply hasSpecialFrom_eq_false_of_all
  intro b hb
  obtain ⟨j, hjlo, hjhi, hget⟩ := sd_mem_slice_getElem? hb
  exact h j hjlo hjhi b hget

private theorem tailScan_scanInv {S : Singletons}
    {effects : ParserStringEffects S} (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      s.n = s.doc.size → q + 1 ≤ j → ScanInv s q j special high →
      match parserTailScan effects q fuel s j special high with
      | .done t close sp hi =>
          t = s ∧ ScanInv s q close sp hi ∧
            ModelFused.findClose s.doc q = some close ∧
            (sp = false → ModelFused.hasSpecial s.doc (q + 1) close = false) ∧
            (sp = false → hi = false → ∀ k, q + 1 ≤ k → k < close →
              (parserDocByte s k).toNat < 0x80) ∧
            (sp = true → ModelFused.hasSpecial s.doc (q + 1) close = true)
      | _ => True := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hdoc hj hinv
      simp only [parserTailScan]
  | succ fuel ih =>
      intro s j special high hdoc hj hinv
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge]
      · simp only [if_neg hge]
        have hjlt : j < s.n := by omega
        have hget := sd_parserDocByte_getElem? (s := s) (i := j) hdoc hjlt
        have hcval : s.doc[j]? = some (parserDocByte s j) := hget
        by_cases hq : parserDocByte s j = 0x22
        · simp only [if_pos hq]
          have hinvKeep := hinv
          rcases hinv with ⟨hfc, hspf, hhi, hspT⟩
          refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
          · exact hinvKeep
          · rw [hfc, findCloseFrom_drop_quote hcval hq]
          · intro hsp0
            apply hasSpecial_eq_false_of_byte
            intro i hi1 hi2 b hb
            have hi_sn : i < s.n := by omega
            have hdi := sd_parserDocByte_getElem? (s := s) (i := i) hdoc hi_sn
            rw [hdi] at hb
            injection hb with hbeq
            subst hbeq
            exact hspf hsp0 i hi1 hi2
          · intro hsp0 hhi0 k hk1 hk2
            by_cases hkj : k < j
            · exact hhi hsp0 hhi0 k hk1 hkj
            · have hke : k = j := by omega
              subst hke
              rw [hq]
              decide
          · intro hspT0
            rcases hspT hspT0 with ⟨k, hk1, hk2, hks⟩
            exact hasSpecial_eq_true_of_mem (bs := s.doc)
              (lo := q + 1) (hi := j) (j := k)
              (sd_parserDocByte_getElem? hdoc (by omega))
              hk1 hk2 hks
        · simp only [if_neg hq]
          by_cases hbs : parserDocByte s j = 0x5C
          · simp only [if_pos hbs]
            cases hf : fastEscapedSource effects s q with
            | accepted t => simp only [hf]
            | failed t e => simp only [hf]
            | declined t =>
                simp only [hf]
                have hstep : ModelFused.findClose s.doc q =
                    ModelFused.findCloseFrom (s.doc.drop (j + 2)).toList (j + 2) := by
                  rcases hinv with ⟨hfc, _, _, _⟩
                  rw [hfc, findCloseFrom_drop_step_escape hcval hbs]
                have hinv2 : ScanInv s q (j + 2) true high := by
                  refine ⟨hstep, ?_, ?_, ?_⟩
                  · intro h; cases h
                  · intro h; cases h
                  · intro _
                    rcases hinv with ⟨_, _, _, hspT⟩
                    cases hsp : special with
                    | true =>
                        rcases hspT hsp with ⟨k, hk1, hk2, hks⟩
                        exact ⟨k, hk1, by omega, hks⟩
                    | false =>
                        exact ⟨j, by omega, by omega, Or.inl hbs⟩
                exact ih s (j + 2) true high hdoc (by omega) hinv2
          · simp only [if_neg hbs]
            let high' := high || decide (0x80 ≤ (parserDocByte s j).toNat)
            have hinv1 : ScanInv s q (j + 1)
                (special || decide (parserDocByte s j < 0x20)) high' := by
              rcases hinv with ⟨hfc, hspf, hhi, hspT⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hfc, findCloseFrom_drop_step_ordinary hcval hq hbs]
              · intro hsp'
                have hsp0 : special = false := by
                  cases special with
                  | false => rfl
                  | true => simp at hsp'
                have hctl : ¬ parserDocByte s j < 0x20 := by
                  intro hlt
                  simp [hsp0, hlt] at hsp'
                intro k hk1 hk2
                by_cases hkj : k < j
                · exact hspf hsp0 k hk1 hkj
                · have hke : k = j := by omega
                  subst hke
                  exact parserSpecialByte_false_of hq hbs hctl
              · intro hsp' hhi'
                have hsp0 : special = false := by
                  cases special with
                  | false => rfl
                  | true => simp at hsp'
                have hhigh0 : high = false := by
                  have := hhi'
                  simp [high'] at this
                  exact this.1
                have hlt80 : (parserDocByte s j).toNat < 0x80 := by
                  have := hhi'
                  simp [high'] at this
                  exact this.2
                intro k hk1 hk2
                by_cases hkj : k < j
                · exact hhi hsp0 hhigh0 k hk1 hkj
                · have hke : k = j := by omega
                  subst hke
                  exact hlt80
              · intro hsp'
                have hcond : (special || decide (parserDocByte s j < 0x20)) = true := hsp'
                rcases Bool.or_eq_true_iff.mp hcond with hspT0 | hlt
                · cases special with
                  | true =>
                      rcases hspT rfl with ⟨k, hk1, hk2, hks⟩
                      exact ⟨k, hk1, by omega, hks⟩
                  | false => simp at hspT0
                · have hctrl : parserDocByte s j < 0x20 := by
                    simpa using hlt
                  exact ⟨j, by omega, by omega, Or.inr hctrl⟩
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20)) high' hdoc (by omega) hinv1


private def ScanDoneFacts (s : ParserState) (q close : Nat)
    (sp hi : Bool) : Prop :=
  ScanInv s q close sp hi ∧
  ModelFused.findClose s.doc q = some close ∧
  (sp = false → ModelFused.hasSpecial s.doc (q + 1) close = false) ∧
  (sp = false → hi = false → ∀ k, q + 1 ≤ k → k < close →
    (parserDocByte s k).toNat < 0x80) ∧
  (sp = true → ModelFused.hasSpecial s.doc (q + 1) close = true)

private theorem scanDoneFacts_of_quote {s : ParserState} {q j : Nat}
    {sp hi : Bool} (hdoc : s.n = s.doc.size) (hjlt : j < s.n)
    (hinv : ScanInv s q j sp hi) (hq : parserDocByte s j = 0x22) :
    ScanDoneFacts s q j sp hi := by
  have hget := sd_parserDocByte_getElem? (s := s) (i := j) hdoc hjlt
  have hcval : s.doc[j]? = some (parserDocByte s j) := hget
  rcases hinv with ⟨hfc, hspf, hhi, hspT⟩
  refine ⟨⟨?_, hspf, hhi, hspT⟩, ?_, ?_, ?_, ?_⟩
  · rw [hfc, findCloseFrom_drop_quote hcval hq]
  · rw [hfc, findCloseFrom_drop_quote hcval hq]
  · intro hsp0
    apply hasSpecial_eq_false_of_byte
    intro i hi1 hi2 b hb
    have hi_sn : i < s.n := by omega
    have hdi := sd_parserDocByte_getElem? (s := s) (i := i) hdoc hi_sn
    rw [hdi] at hb
    injection hb with hbeq
    subst hbeq
    exact hspf hsp0 i hi1 hi2
  · intro hsp0 hhi0 k hk1 hk2
    by_cases hkj : k < j
    · exact hhi hsp0 hhi0 k hk1 hkj
    · have hke : k = j := by omega
      subst hke
      rw [hq]
      decide
  · intro hspT0
    rcases hspT hspT0 with ⟨k, hk1, hk2, hks⟩
    exact hasSpecial_eq_true_of_mem (bs := s.doc)
      (lo := q + 1) (hi := j) (j := k)
      (sd_parserDocByte_getElem? hdoc (by omega))
      hk1 hk2 hks

private theorem list_any_false_mem {p : UInt8 → Bool} {l : List UInt8}
    (h : l.any p = false) : ∀ b ∈ l, p b = false := by
  induction l with
  | nil => intro b hb; simp at hb
  | cons a t ih =>
      simp only [List.any_cons] at h
      rw [Bool.or_eq_false_iff] at h
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hm
      · exact h.1
      · exact ih h.2 b hm

private theorem block_get (s : ParserState) (i t : Nat) (ht : t < 32) :
    ((List.range 32).map (fun k => parserDocByte s (i + k)))[t]? =
      some (parserDocByte s (i + t)) := by
  rw [List.getElem?_map, List.getElem?_range ht]
  rfl

private theorem block_mem (s : ParserState) (i t : Nat) (ht : t < 32) :
    parserDocByte s (i + t) ∈
      (List.range 32).map (fun k => parserDocByte s (i + k)) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp (block_get s i t ht)
  exact List.mem_iff_getElem.mpr ⟨t, hlt, hget⟩

private theorem scanDoneFacts_of_special {s : ParserState} {q close : Nat} {hi : Bool}
    (hinv : ScanInv s q close true hi)
    (hfc : ModelFused.findClose s.doc q = some close)
    (hsp : ModelFused.hasSpecial s.doc (q + 1) close = true) :
    ScanDoneFacts s q close true hi := by
  refine ⟨hinv, hfc, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro _; exact hsp

private theorem blockScan_scanInv {S : Singletons}
    {effects : ParserStringEffects S} (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      s.n = s.doc.size → q + 1 ≤ i → special = false →
      ScanInv s q i special hvHigh →
      match parserBlockScan effects q fuel s i special hvHigh with
      | .done t close sp hi =>
          t = s ∧ ScanDoneFacts s q close sp hi
      | _ => True := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hdoc hi hsp hinv
      simp only [parserBlockScan]
      have h := tailScan_scanInv (effects := effects) q (s.n + 1) s i
        special hvHigh hdoc hi hinv
      simpa [ScanDoneFacts] using h
  | succ fuel ih =>
      intro s i special hvHigh hdoc hi hsp hinv
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            dsimp only
            have hmemBlock : ∀ t, t < 32 →
                parserDocByte s (i + t) ∈ block := by
              intro t ht
              exact block_mem s i t ht
            have hallBlock : ∀ t, t < 32 →
                parserSpecialByte (parserDocByte s (i + t)) = false :=
              fun t ht => parserFirstSpecial?_none_mem hfs _ (hmemBlock t ht)
            have hvHighFalse : hvHigh' = false → hvHigh = false ∧
                ∀ t, t < 32 → (parserDocByte s (i + t)).toNat < 0x80 := by
              intro hh
              have hor := hh
              simp only [hvHigh', Bool.or_eq_false_iff] at hor
              refine ⟨hor.1, ?_⟩
              intro t ht
              have hp := list_any_false_mem hor.2 (parserDocByte s (i + t))
                (hmemBlock t ht)
              simpa using hp
            have hinvNext : ScanInv s q (i + 32) special hvHigh' := by
              rcases hinv with ⟨hfc, hspf, hhi, hspT⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · have hsteps : ModelFused.findCloseFrom
                    (s.doc.drop i).toList i =
                    ModelFused.findCloseFrom (s.doc.drop (i + 32)).toList
                      (i + 32) := by
                  apply findCloseFrom_drop_ordinary_range (by omega)
                  intro j hj1 hj2
                  have hjlt : j < s.doc.length := by
                    rw [ByteString.length_eq_size, ← hdoc]
                    omega
                  have hget := sd_parserDocByte_getElem? (s := s) (i := j) hdoc
                    (by rw [hdoc]; exact hjlt)
                  refine ⟨parserDocByte s j, hget, ?_, ?_⟩
                  · have hspj := hallBlock (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).1
                  · have hspj := hallBlock (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).2.1
                rw [hfc, hsteps]
              · intro _ k hk1 hk2
                by_cases hki : k < i
                · exact hspf hsp k hk1 hki
                · have hspj := hallBlock (k - i) (by omega)
                  rw [show i + (k - i) = k by omega] at hspj
                  exact hspj
              · intro _ hh k hk1 hk2
                by_cases hki : k < i
                · exact hhi hsp (hvHighFalse hh).1 k hk1 hki
                · have hpt := (hvHighFalse hh).2 (k - i) (by omega)
                  rw [show i + (k - i) = k by omega] at hpt
                  exact hpt
              · intro htrue
                rw [hsp] at htrue
                cases htrue
            exact ih s (i + 32) special hvHigh' hdoc (by omega) hsp hinvNext
        | some k =>
            dsimp only
            have hklt : k < block.length := parserFirstSpecial?_lt hfs
            have hk32 : k < 32 := by simpa [block] using hklt
            have hiat : i + k < s.n := by omega
            have hgeAt : q + 1 ≤ i + k := by omega
            have hmemBlock : ∀ t, t < 32 →
                parserDocByte s (i + t) ∈ block := by
              intro t ht
              exact block_mem s i t ht
            have hpref : ∀ t, t < k →
                parserSpecialByte (parserDocByte s (i + t)) = false := by
              intro t ht
              have hb := block_get s i t (by omega)
              have hb' : block[t]? = some (parserDocByte s (i + t)) := by
                simpa [block] using hb
              exact parserFirstSpecial?_prefix hfs t ht _ hb'
            obtain ⟨bk, hbk, hbspecial⟩ := parserFirstSpecial?_some_special hfs
            have hbkval : bk = parserDocByte s (i + k) := by
              have hb := block_get s i k hk32
              have hb' : block[k]? = some (parserDocByte s (i + k)) := by
                simpa [block] using hb
              rw [hb'] at hbk
              injection hbk with h
              exact h.symm
            subst bk
            have hinvAt : ScanInv s q (i + k) false hvHigh' := by
              rcases hinv with ⟨hfc, hspf, hhi, hspT⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · have hsteps : ModelFused.findCloseFrom
                    (s.doc.drop i).toList i =
                    ModelFused.findCloseFrom (s.doc.drop (i + k)).toList
                      (i + k) := by
                  apply findCloseFrom_drop_ordinary_range (by omega)
                  intro j hj1 hj2
                  have hjlt : j < s.doc.length := by
                    rw [ByteString.length_eq_size, ← hdoc]
                    omega
                  have hget := sd_parserDocByte_getElem? (s := s) (i := j) hdoc
                    (by rw [hdoc]; exact hjlt)
                  refine ⟨parserDocByte s j, hget, ?_, ?_⟩
                  · have hspj := hpref (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).1
                  · have hspj := hpref (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).2.1
                rw [hfc, hsteps]
              · intro _ kk hk1 hk2
                by_cases hki : kk < i
                · exact hspf hsp kk hk1 hki
                · have hspj := hpref (kk - i) (by omega)
                  rw [show i + (kk - i) = kk by omega] at hspj
                  exact hspj
              · intro _ hh kk hk1 hk2
                by_cases hki : kk < i
                · have hor := hh
                  simp only [hvHigh', Bool.or_eq_false_iff] at hor
                  exact hhi hsp hor.1 kk hk1 hki
                · have hor := hh
                  simp only [hvHigh', Bool.or_eq_false_iff] at hor
                  have hpt := (list_any_false_mem hor.2)
                    (parserDocByte s (i + (kk - i))) (hmemBlock (kk - i) (by omega))
                  rw [show i + (kk - i) = kk by omega] at hpt
                  simpa using hpt
              · intro htrue; cases htrue
            have hbgetAt := sd_parserDocByte_getElem? (s := s) (i := i + k)
              hdoc hiat
            by_cases hqat : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hqat]
              have hdf := scanDoneFacts_of_quote hdoc hiat hinvAt hqat
              exact ⟨trivial, hdf⟩
            · simp only [if_neg hqat]
              by_cases hbsat : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hbsat]
                cases hf : fastEscapedSource effects s q with
                | accepted t => simp only [hf]
                | failed t e => simp only [hf]
                | declined t =>
                    simp only [hf]
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close =>
                        simp only [hclose]
                        have hstep : ModelFused.findClose s.doc q =
                            ModelFused.findCloseFrom (s.doc.drop (i + k + 2)).toList
                              (i + k + 2) := by
                          rcases hinvAt with ⟨hfcAt, _, _, _⟩
                          rw [hfcAt, findCloseFrom_drop_step_escape hbgetAt hbsat]
                        have hatLt : i + k < close := by
                          rcases hinvAt with ⟨hfcAt, _, _, _⟩
                          have hclEq : ModelFused.findCloseFrom
                              (s.doc.drop (i + k + 2)).toList (i + k + 2) =
                              some close := by
                            rw [← hstep]; exact hclose
                          have hge := ModelFused.findCloseFrom_ge
                            (s.doc.drop (i + k + 2)).toList (i + k + 2) close hclEq
                          omega
                        have hquote := ModelFused.findClose_get_quote hclose
                        have hfcClose := findCloseFrom_drop_quote hquote rfl
                        have hspTrue := hasSpecial_eq_true_of_mem hbgetAt hgeAt
                          hatLt (Or.inl hbsat)
                        have hinvClose : ScanInv s q close true hvHigh' := by
                          refine ⟨hclose.trans hfcClose.symm, ?_, ?_, ?_⟩
                          · intro h; cases h
                          · intro h; cases h
                          · intro _
                            exact ⟨i + k, hgeAt, hatLt, Or.inl hbsat⟩
                        have hdf := scanDoneFacts_of_special hinvClose hclose hspTrue
                        exact ⟨trivial, hdf⟩
                    | none => simp only [hclose]
              · simp only [if_neg hbsat]
                have hbctl : parserDocByte s (i + k) < 0x20 := by
                  have ht := hbspecial
                  unfold parserSpecialByte at ht
                  simp only [decide_eq_true_eq] at ht
                  rcases ht with (h | h | h)
                  · exact absurd h hqat
                  · exact absurd h hbsat
                  · exact h
                cases hclose : ModelFused.findClose s.doc q with
                | some close =>
                    simp only [hclose]
                    have hstep : ModelFused.findClose s.doc q =
                        ModelFused.findCloseFrom (s.doc.drop (i + k)).toList
                          (i + k) := by
                      rcases hinvAt with ⟨hfcAt, _, _, _⟩
                      exact hfcAt
                    have hclEq : ModelFused.findCloseFrom
                        (s.doc.drop (i + k)).toList (i + k) = some close := by
                      rw [← hstep]; exact hclose
                    have hgetClose := ModelFused.findCloseFrom_get
                      (s.doc.drop (i + k)).toList (i + k) close hclEq
                    have hatLt : i + k < close := by
                      by_cases hlt : i + k < close
                      · exact hlt
                      · exfalso
                        have hge' := ModelFused.findCloseFrom_ge
                          (s.doc.drop (i + k)).toList (i + k) close hclEq
                        have hEq : close = i + k := by omega
                        subst hEq
                        have hd := ByteString.drop_eq_getElem_cons hbgetAt
                        have ht := congrArg ByteArray.toList hd
                        rw [ByteString.toList_cons] at ht
                        rw [Nat.sub_self] at hgetClose
                        rw [ht] at hgetClose
                        simp only [List.getElem?_cons_zero,
                          Option.some.injEq] at hgetClose
                        exact hqat hgetClose
                    have hquote := ModelFused.findClose_get_quote hclose
                    have hfcClose := findCloseFrom_drop_quote hquote rfl
                    have hspTrue := hasSpecial_eq_true_of_mem hbgetAt hgeAt
                      hatLt (Or.inr hbctl)
                    have hinvClose : ScanInv s q close true hvHigh' := by
                      refine ⟨hclose.trans hfcClose.symm, ?_, ?_, ?_⟩
                      · intro h; cases h
                      · intro h; cases h
                      · intro _
                        exact ⟨i + k, hgeAt, hatLt, Or.inr hbctl⟩
                    have hdf := scanDoneFacts_of_special hinvClose hclose hspTrue
                    exact ⟨trivial, hdf⟩
                | none => simp only [hclose]
      · simp only [if_neg hfit]
        have h := tailScan_scanInv (effects := effects) q (s.n + 1) s i
          special hvHigh hdoc hi hinv
        simpa [ScanDoneFacts] using h


private theorem parserStringScanSource_done_semantics {S : Singletons}
    {effects : ParserStringEffects S} {s s0 : ParserState} {q close : Nat}
    {sp hi : Bool} (hinv : ParserInv S s)
    (h : parserStringScanSource effects s q = .done s0 close sp hi) :
    s0 = s ∧ ScanDoneFacts s q close sp hi := by
  unfold parserStringScanSource at h
  have hsem := blockScan_scanInv (effects := effects) q (s.n + 1) s (q + 1)
    false false hinv.docShape (by omega) rfl (scanInv_init s q)
  rw [h] at hsem
  simpa using hsem


private theorem sd_plain_ascii_model {s : ParserState} {bodyStart close : Nat}
    (hdoc : s.n = s.doc.size) (hstart : bodyStart ≤ close)
    (hclose : close ≤ s.n)
    (hlt : ∀ k, bodyStart ≤ k → k < close →
      (parserDocByte s k).toNat < 0x80) :
    ModelFused.decodeBody s.doc bodyStart close =
        some ((parserBodyBytes s bodyStart close).map
          (fun b => b.toNat)) ∧
      ModelFused.bodyNonchar s.doc bodyStart close = none := by
  have hasc : ∀ b ∈ parserBodyBytes s bodyStart close, b.toNat ≤ 0x7F := by
    intro b hb
    obtain ⟨j, hjlo, hjhi, hget⟩ := sd_mem_parserBodyBytes_getElem? hb
    have hjltn : j < s.n := by
      have hlt' := (ByteString.getElem?_eq_some_iff.mp hget).1
      rw [ByteString.length_eq_size] at hlt'
      omega
    have hdb := sd_parserDocByte_getElem? hdoc hjltn
    rw [hdb] at hget
    injection hget with hbeq
    subst hbeq
    have := hlt j hjlo hjhi
    omega
  exact ⟨sd_decodeBody_parserBodyBytes_ascii hdoc hclose hasc,
    sd_bodyNonchar_parserBodyBytes_ascii hasc⟩

/-! ## String denotation assembly helpers -/

private theorem sd_cacheStore_slot_preserved {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bytes : List UInt8} {len : Nat} {obj : ObjId}
    {ps : PyStr}
    (hinv : ParserInv S s) (hlen : len ≤ bytes.length)
    (hlive : s.snk.base.refs.inv.heap.live obj = true)
    (herr : obj ∉ s.snk.base.refs.inv.errRefs)
    (hids : obj ∉ s.keyCache.ids)
    (hcell : CellIs s.snk.base.refs.inv obj (.str ps)) :
    CellIs (effects.cacheStore s bytes len obj).snk.base.refs.inv obj
      (.str ps) := by
  rcases cs_cacheStore_full heff hinv hlen hlive herr with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hevict⟩
  rcases hcell with ⟨c, hlook, hobj⟩
  rcases hevict obj c hlook with
    ⟨c', hlook', hobj'⟩ | ⟨hnone, hown, old, hold, hobjEq⟩
  · exact ⟨c', hlook', hobj'.trans hobj⟩
  · have hmem : old ∈ s.keyCache.ids :=
      keyCacheStoreOld_mem_ids_local hinv.keyCacheValid.single_len
        hinv.keyCacheValid.table_len hold
    have hmemObj : obj ∈ s.keyCache.ids := by rwa [hobjEq]
    exact absurd hmemObj hids

private theorem sd_stringAt_plain_done {bs : Bytes} {q close : Nat}
    {cs : List Nat}
    (hfind : ModelFused.findClose bs q = some close)
    (hspecial : ModelFused.hasSpecial bs (q + 1) close = false)
    (hdec : ModelFused.decodeBody bs (q + 1) close = some cs)
    (hbn : ModelFused.bodyNonchar bs (q + 1) close = none) :
    ∃ p : ModelFused.Parsed q,
      ModelFused.stringAt bs q = .done p ∧
      p.value = .string cs ∧ p.next = close + 1 := by
  have hlt : q < close + 1 := by
    have hge := ModelFused.findCloseFrom_ge (bs.drop (q + 1)).toList
      (q + 1) close (by simpa [ModelFused.findClose] using hfind)
    omega
  let p : ModelFused.Parsed q :=
    { value := .string cs, next := close + 1, consumed := hlt }
  refine ⟨p, ?_, rfl, rfl⟩
  rw [sd_stringAt_some_eq hfind]
  simp [hspecial, hdec, hbn]
  rfl

private theorem sd_stringAt_plain_badUtf8 {bs : Bytes} {q close : Nat}
    (hfind : ModelFused.findClose bs q = some close)
    (hspecial : ModelFused.hasSpecial bs (q + 1) close = false)
    (hdec : ModelFused.decodeBody bs (q + 1) close = none) :
    ModelFused.stringAt bs q = .bad ⟨.badUtf8, bs.length⟩ := by
  rw [sd_stringAt_some_eq hfind]
  simp [hspecial, hdec]

private theorem sd_stringAt_plain_nonchar {bs : Bytes} {q close k : Nat}
    (hfind : ModelFused.findClose bs q = some close)
    (hspecial : ModelFused.hasSpecial bs (q + 1) close = false)
    {cs : List Nat}
    (hdec : ModelFused.decodeBody bs (q + 1) close = some cs)
    (hbn : ModelFused.bodyNonchar bs (q + 1) close = some k) :
    ModelFused.stringAt bs q = .bad ⟨.noncharacter, k⟩ := by
  rw [sd_stringAt_some_eq hfind]
  simp [hspecial, hdec, hbn]

private theorem sd_stringAt_escaped_done {bs : Bytes} {q close : Nat}
    {cs : List Nat}
    (hfind : ModelFused.findClose bs q = some close)
    (hspecial : ModelFused.hasSpecial bs (q + 1) close = true)
    (hdec : ModelFused.decodeEscaped bs q (q + 1) close = .done cs) :
    ∃ p : ModelFused.Parsed q,
      ModelFused.stringAt bs q = .done p ∧
      p.value = .string cs ∧ p.next = close + 1 := by
  have hlt : q < close + 1 := by
    have hge := ModelFused.findCloseFrom_ge (bs.drop (q + 1)).toList
      (q + 1) close (by simpa [ModelFused.findClose] using hfind)
    omega
  let p : ModelFused.Parsed q :=
    { value := .string cs, next := close + 1, consumed := hlt }
  refine ⟨p, ?_, rfl, rfl⟩
  rw [sd_stringAt_some_eq hfind]
  simp [hspecial, hdec]
  rfl

private theorem sd_doc_size_eq {s : ParserState} (hs : s.n = s.doc.size) :
    s.doc.length = s.n := by
  rw [ByteString.length_eq_size]
  exact hs.symm

private theorem sd_parseStringHighSource_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {bodyStart close : Nat} {cacheKeys : Bool}
    (hinv : ParserInv S s)
    (hspecial : ModelFused.hasSpecial s.doc bodyStart close = false)
    (hfind : ModelFused.findClose s.doc s.i = some close)
    (hbodyStart : bodyStart = s.i + 1)
    (hhi : close + 1 ≤ s.n) :
    match parseStringHighSource effects s bodyStart close cacheKeys with
    | .ok t => ParseStringOutcomeDenotes S s cacheKeys
        (.ok { t with i := close + 1 }) (ModelFused.stringAt s.doc s.i)
    | .error t e => ParseStringOutcomeDenotes S s cacheKeys
        (.error t e) (ModelFused.stringAt s.doc s.i)
    | .outOfFuel t => False := by
  unfold parseStringHighSource
  dsimp only
  let s1 : ParserState := { s with sawHigh := true }
  have hinv1 : ParserInv S s1 := parserInv_set_sawHigh (S := S) hinv
  have hspecial0 : ModelFused.hasSpecial s.doc (s.i + 1) close = false := by
    rw [← hbodyStart]
    exact hspecial
  have hspecialS : ModelFused.hasSpecial s1.doc (s.i + 1) close = false := by
    simpa [s1] using hspecial0
  have hfindS : ModelFused.findClose s1.doc s.i = some close := by
    simpa [s1] using hfind
  have hclosele : close ≤ s.n := by omega
  have hfcFrom : ModelFused.findCloseFrom (s.doc.drop (s.i + 1)).toList
      (s.i + 1) = some close := by
    simpa [ModelFused.findClose] using hfind
  have hstart0 : s.i + 1 ≤ close :=
    ModelFused.findCloseFrom_ge (s.doc.drop (s.i + 1)).toList (s.i + 1)
      close hfcFrom
  have hstart : bodyStart ≤ close := by omega
  have hdoc : s.n = s.doc.size := hinv.docShape
  have hdocLen : s.doc.length = s.n := sd_doc_size_eq hdoc
  cases hdec : ModelFused.decodeBody s.doc bodyStart close with
  | none =>
      dsimp only
      have hdec0 : ModelFused.decodeBody s.doc (s.i + 1) close = none := by
        rw [← hbodyStart]
        exact hdec
      have hstringAt := sd_stringAt_plain_badUtf8 (bs := s.doc)
        (q := s.i) (close := close)
        (hfind := hfind)
        (hspecial := hspecial0)
        (hdec := hdec0)
      rw [hstringAt, hdocLen]
      change ParseStringOutcomeDenotes S s cacheKeys
        (parserFailOutcome { s with sawHigh := true }
          (sinkReasonOfModel ModelFused.RefusalReason.badUtf8) s.n)
        (.bad ⟨ModelFused.RefusalReason.badUtf8, s.n⟩)
      rcases sd_refusalDenotes_fail_sawHigh (s := s)
          (r := ModelFused.RefusalReason.badUtf8) (off := s.n)
          (Nat.le_refl _) with ⟨t, hsrc, hden⟩
      rw [hsrc]
      unfold ParseStringOutcomeDenotes
      rcases hden with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨rfl, h1, h2, h3, h4, h5, by intro _; exact h6⟩
  | some cs =>
      dsimp only
      have hdec0 : ModelFused.decodeBody s.doc (s.i + 1) close =
          some cs := by
        rw [← hbodyStart]
        exact hdec
      cases hbn : ModelFused.bodyNonchar s.doc bodyStart close with
      | some k =>
          dsimp only
          have hbn0 : ModelFused.bodyNonchar s.doc (s.i + 1) close =
              some k := by
            rw [← hbodyStart]
            exact hbn
          have hstringAt := sd_stringAt_plain_nonchar (bs := s.doc)
            (q := s.i) (close := close) (k := k)
            (hfind := hfind)
            (hspecial := hspecial0)
            (hdec := hdec0) (hbn := hbn0)
          rw [hstringAt]
          change ParseStringOutcomeDenotes S s cacheKeys
            (parserFailOutcome { s with sawHigh := true }
              (sinkReasonOfModel ModelFused.RefusalReason.noncharacter) k)
            (.bad ⟨ModelFused.RefusalReason.noncharacter, k⟩)
          have hklt : k < close := cs_bodyNonchar_lt hbn
          have hk : k ≤ s.n := by omega
          rcases sd_refusalDenotes_fail_sawHigh (s := s)
              (r := ModelFused.RefusalReason.noncharacter) (off := k) hk with
            ⟨t, hsrc, hden⟩
          rw [hsrc]
          unfold ParseStringOutcomeDenotes
          rcases hden with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨rfl, h1, h2, h3, h4, h5, by intro _; exact h6⟩
      | none =>
          dsimp only
          have hbn0 : ModelFused.bodyNonchar s.doc (s.i + 1) close =
              none := by
            rw [← hbodyStart]
            exact hbn
          have hstringAt := sd_stringAt_plain_done (bs := s.doc)
            (q := s.i) (close := close) (cs := cs)
            (hfind := hfind)
            (hspecial := hspecial0)
            (hdec := hdec0) (hbn := hbn0)
          rcases hstringAt with ⟨p, hstrEq, hpval, hpnext⟩
          let body := parserBodyBytes s1 bodyStart close
          let nchars := cs.length
          let maxchar := parserMaxCodePoint cs
          have hbodyEq : body = parserBodyBytes s bodyStart close := by
            simp [body, parserBodyBytes, s1]
          have hbodyLen : (parserBodyBytes s bodyStart close).length =
              close - bodyStart :=
            parserBodyBytes_length_local hdoc hstart hclosele
          have hdecLit : ModelFused.decodeBody (ByteString.literal
              (parserBodyBytes s bodyStart close)) 0 (close - bodyStart) =
              some cs := by
            rw [← hdec]
            exact decodeBody_parserBodyBytes_eq (s := s) hstart hdoc hclosele
          cases hnew : effects.newUnicodeKnown s1 body nchars maxchar with
          | error f =>
              dsimp only
              have hf : f = .pyError := by
                exact heff.newUnicodeKnown_err hinv1 hnew
              subst hf
              cases hpb : effects.pushBuilt s1 (.error .pyError) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      have hsh := sd_pushBuilt_error_err heff hinv1 hpb
                      rcases hsh with
                        ⟨hno, hInv2, hdoc2, hn2, hi2, href2, hsaw2,
                          hco2, hkc2, hmem2, hfrm2, hstack2, hroot2,
                          hHeap2⟩
                      have he : ScanError.ofFail f2 = .noMemory := by
                        rw [hno]; rfl
                      apply sd_denotes_noMemory (S := S) (s := s) (t := s2)
                        (cacheKeys := cacheKeys) (e := ScanError.ofFail f2)
                        he
                      · rw [hi2]
                      · rw [hdoc2]
                      · rw [hn2]
                      · rw [href2]
                      · rw [hco2]
                      · intro hck
                        rw [hkc2]
                      · exact hInv2
                  | ok u =>
                      cases u
                      dsimp only
                      have hsh := sd_pushBuilt_error_ok heff hinv1 hpb
                      rcases hsh with
                        ⟨hInv2, hdoc2, hn2, hi2, href2, hsaw2, hco2,
                          hkc2, hroot2, hpend2, hHeap2⟩
                      have hhi2 : close + 1 ≤ s2.n := by rw [hn2]; exact hhi
                      have hinvT : ParserInv S
                          { s2 with i := close + 1 } :=
                        parserInv_set_i hInv2 hhi2
                      rw [hstrEq]
                      refine sd_denotes_ok (S := S) (s := s)
                        (t := { s2 with i := close + 1 })
                        (cacheKeys := cacheKeys) (p := p) (cs := cs)
                        hpval ?_ ?_ ?_ ?_ ?_ ?_ ?_ hinvT none ?_ ?_
                      · show close + 1 = p.next
                        exact hpnext.symm
                      · intro _
                        show s2.sawHigh = true
                        rw [hsaw2]
                      · show s2.doc = s.doc
                        rw [hdoc2]
                      · show s2.n = s.n
                        rw [hn2]
                      · show s2.refusal = s.refusal
                        rw [href2]
                      · show s2.cacheOn = s.cacheOn
                        rw [hco2]
                      · intro hck
                        show s2.keyCache = s.keyCache
                        rw [hkc2]
                      · show ParserRootSlot s2.snk none
                        exact hroot2
                      · refine Or.inr ?_
                        show ParserNullPlaceholder s2.snk none
                        exact ⟨rfl, hpend2⟩
          | ok pair =>
              obtain ⟨s2, obj⟩ := pair
              dsimp only
              obtain ⟨st, cs', hcell2, hcp2, hdecLit2, hInv2, hdoc2,
                hn2, hi2, href2, hsaw2, hk2, hco2, hfr2⟩ :=
                sd_newUnicodeKnown_ok_full heff hinv1 hnew
              have hcsEq : cs' = cs := by
                have h1 : ModelFused.decodeBody (ByteString.literal body) 0
                    body.length = some cs := by
                  rw [hbodyEq]
                  rw [show (parserBodyBytes s bodyStart close).length =
                    close - bodyStart from hbodyLen]
                  exact hdecLit
                rw [h1] at hdecLit2
                injection hdecLit2 with hEq
                exact hEq.symm
              have hcpcs : st.codePoints = cs := by
                rw [hcp2]
                exact hcsEq
              obtain ⟨hInv2b, hsr2, hpre2, hfresh2⟩ :=
                newUnicodeKnown_ok_facts (effects := effects) heff
                  (s := s1) (s' := s2) (bytes := body) (nchars := nchars)
                  (maxchar := maxchar) (o := obj) hinv1 hnew
              cases hpb : effects.pushBuilt s2 (.ok obj) with
              | mk s3 res =>
                  cases res with
                  | error f2 =>
                      dsimp only
                      have hsh := sd_pushBuilt_ok_err heff hInv2 hpre2 hpb
                      rcases hsh with
                        ⟨hno, hInv3, hdoc3, hn3, hi3, href3, hsaw3,
                          hco3, hkc3, hmem3, hfrm3, hstack3, hroot3⟩
                      have he : ScanError.ofFail f2 = .noMemory := by
                        rw [hno]; rfl
                      apply sd_denotes_noMemory (S := S) (s := s) (t := s3)
                        (cacheKeys := cacheKeys) (e := ScanError.ofFail f2)
                        he
                      · rw [hi3, hi2]
                      · rw [hdoc3, hdoc2]
                      · rw [hn3, hn2]
                      · rw [href3, href2]
                      · rw [hco3, hco2]
                      · intro hck
                        rw [hkc3, hk2]
                      · exact hInv3
                  | ok u =>
                      cases u
                      dsimp only
                      have hsh := sd_pushBuilt_ok_ok heff hInv2 hpre2 hpb
                      rcases hsh with
                        ⟨hInv3, hdoc3, hn3, hi3, href3, hsaw3, hco3,
                          hkc3, hfrm3, hroot3, hinvEq3, hpend3⟩
                      have hdoc3s : s3.doc = s.doc := by
                        rw [hdoc3, hdoc2]
                      have hn3s : s3.n = s.n := by
                        rw [hn3, hn2]
                      have href3s : s3.refusal = s.refusal := by
                        rw [href3, href2]
                      have hco3s : s3.cacheOn = s.cacheOn := by
                        rw [hco3, hco2]
                      have hk3s : s3.keyCache = s.keyCache := by
                        rw [hkc3, hk2]
                      have hcell3 : CellIs s3.snk.base.refs.inv obj (.str st) := by
                        rw [hinvEq3]
                        exact hcell2
                      have hsawT : s.sawHigh = true → s3.sawHigh = true := by
                        intro _
                        exact hsaw3.trans (hsaw2.trans
                          (show s1.sawHigh = true from rfl))
                      cases cacheKeys with
                      | false =>
                          have hhi3 : close + 1 ≤ s3.n := by
                            rw [hn3s]; exact hhi
                          have hinvT : ParserInv S
                              { s3 with i := close + 1 } :=
                            parserInv_set_i hInv3 hhi3
                          rw [hstrEq]
                          refine sd_denotes_ok (S := S) (s := s)
                            (t := { s3 with i := close + 1 })
                            (cacheKeys := false) (p := p) (cs := cs)
                            hpval ?_ ?_ ?_ ?_ ?_ ?_ ?_ hinvT (some obj) ?_ ?_
                          · show close + 1 = p.next
                            exact hpnext.symm
                          · intro hs
                            show s3.sawHigh = true
                            exact hsawT hs
                          · show s3.doc = s.doc
                            exact hdoc3s
                          · show s3.n = s.n
                            exact hn3s
                          · show s3.refusal = s.refusal
                            exact href3s
                          · show s3.cacheOn = s.cacheOn
                            exact hco3s
                          · intro _
                            show s3.keyCache = s.keyCache
                            exact hk3s
                          · show ParserRootSlot s3.snk (some obj)
                            exact hroot3
                          · refine Or.inl ?_
                            show ParserValueDenotes S s3.mem s3.snk (some obj)
                              p.value
                            rw [hpval]
                            exact ParserValueDenotes.string obj st cs hcell3 hcpcs
                      | true =>
                          by_cases hgate :
                              ((decide (close - bodyStart ≤ keyCacheMaxKey) &&
                                parserCacheUsable s3) = true)
                          · rw [if_pos hgate]
                            have hlive3 : s3.snk.base.refs.inv.heap.live obj =
                                true :=
                              parserInv_rootSlot_live (S := S) hInv3 hroot3
                            obtain ⟨hInvR, hdocR, hnR, hiR, hrefR, hsawR,
                              hcoR, hkR, hstkR, hrtR, hfrmR, herrR,
                              hHeapR, hOwnR⟩ :=
                              cs_rememberKey_full (effects := effects) heff
                                (s := s3) (bytes := body)
                                (len := close - bodyStart) (obj := obj)
                                hInv3 hlive3
                            have hdocRs : (effects.rememberKey s3 body
                                (close - bodyStart) obj).doc = s.doc := by
                              rw [hdocR, hdoc3s]
                            have hnRs : (effects.rememberKey s3 body
                                (close - bodyStart) obj).n = s.n := by
                              rw [hnR, hn3s]
                            have hrefRs : (effects.rememberKey s3 body
                                (close - bodyStart) obj).refusal = s.refusal := by
                              rw [hrefR, href3s]
                            have hcoRs : (effects.rememberKey s3 body
                                (close - bodyStart) obj).cacheOn = s.cacheOn := by
                              rw [hcoR, hco3s]
                            have hsawRs : s.sawHigh = true →
                                (effects.rememberKey s3 body
                                  (close - bodyStart) obj).sawHigh = true := by
                              intro hs
                              rw [hsawR]
                              exact hsawT hs
                            have hhiR : close + 1 ≤
                                (effects.rememberKey s3 body
                                  (close - bodyStart) obj).n := by
                              rw [hnRs]; exact hhi
                            have hinvT : ParserInv S
                                { effects.rememberKey s3 body
                                    (close - bodyStart) obj with
                                  i := close + 1 } :=
                              parserInv_set_i hInvR hhiR
                            have hrootR : ParserRootSlot
                                (effects.rememberKey s3 body
                                  (close - bodyStart) obj).snk (some obj) :=
                              ParserRootSlot.of_eq hfrmR hstkR hrtR hroot3
                            have hcellR : CellIs
                                (effects.rememberKey s3 body
                                  (close - bodyStart) obj).snk.base.refs.inv
                                obj (.str st) :=
                              cellIs_of_heap_obj_pres hHeapR hcell3
                            rw [hstrEq]
                            refine sd_denotes_ok (S := S) (s := s)
                              (t := { effects.rememberKey s3 body
                                  (close - bodyStart) obj with
                                i := close + 1 })
                              (cacheKeys := true) (p := p) (cs := cs)
                              hpval ?_ ?_ ?_ ?_ ?_ ?_ ?_ hinvT (some obj) ?_ ?_
                            · show close + 1 = p.next
                              exact hpnext.symm
                            · intro hs
                              show (effects.rememberKey s3 body
                                (close - bodyStart) obj).sawHigh = true
                              exact hsawRs hs
                            · show (effects.rememberKey s3 body
                                  (close - bodyStart) obj).doc = s.doc
                              exact hdocRs
                            · show (effects.rememberKey s3 body
                                  (close - bodyStart) obj).n = s.n
                              exact hnRs
                            · show (effects.rememberKey s3 body
                                  (close - bodyStart) obj).refusal = s.refusal
                              exact hrefRs
                            · show (effects.rememberKey s3 body
                                  (close - bodyStart) obj).cacheOn = s.cacheOn
                              exact hcoRs
                            · intro hck
                              cases hck
                            · show ParserRootSlot
                                (effects.rememberKey s3 body
                                  (close - bodyStart) obj).snk (some obj)
                              exact hrootR
                            · refine Or.inl ?_
                              show ParserValueDenotes S
                                (effects.rememberKey s3 body
                                  (close - bodyStart) obj).mem
                                (effects.rememberKey s3 body
                                  (close - bodyStart) obj).snk
                                (some obj) p.value
                              rw [hpval]
                              exact ParserValueDenotes.string obj st cs
                                hcellR hcpcs
                          · rw [if_neg hgate]
                            have hhi3 : close + 1 ≤ s3.n := by
                              rw [hn3s]; exact hhi
                            have hinvT : ParserInv S
                                { s3 with i := close + 1 } :=
                              parserInv_set_i hInv3 hhi3
                            rw [hstrEq]
                            refine sd_denotes_ok (S := S) (s := s)
                              (t := { s3 with i := close + 1 })
                              (cacheKeys := true) (p := p) (cs := cs)
                              hpval ?_ ?_ ?_ ?_ ?_ ?_ ?_ hinvT (some obj) ?_ ?_
                            · show close + 1 = p.next
                              exact hpnext.symm
                            · intro hs
                              show s3.sawHigh = true
                              exact hsawT hs
                            · show s3.doc = s.doc
                              exact hdoc3s
                            · show s3.n = s.n
                              exact hn3s
                            · show s3.refusal = s.refusal
                              exact href3s
                            · show s3.cacheOn = s.cacheOn
                              exact hco3s
                            · intro hck
                              cases hck
                            · show ParserRootSlot s3.snk (some obj)
                              exact hroot3
                            · refine Or.inl ?_
                              show ParserValueDenotes S s3.mem s3.snk
                                (some obj) p.value
                              rw [hpval]
                              exact ParserValueDenotes.string obj st cs
                                hcell3 hcpcs

private theorem sd_set_i_ok_value {S : Singletons} {s t : ParserState}
    {cacheKeys : Bool} {close : Nat} {p : ModelFused.Parsed s.i}
    {obj : ObjId} {st : PyStr} {cs : List Nat}
    (hinvT : ParserInv S t)
    (hdoc : t.doc = s.doc) (hn : t.n = s.n) (href : t.refusal = s.refusal)
    (hco : t.cacheOn = s.cacheOn)
    (hsaw : s.sawHigh = true → t.sawHigh = true)
    (hkc : cacheKeys = false → t.keyCache = s.keyCache)
    (hclose : close + 1 ≤ t.n)
    (hpval : p.value = .string cs)
    (hpnext : p.next = close + 1)
    (hslot : ParserRootSlot t.snk (some obj))
    (hcell : CellIs t.snk.base.refs.inv obj (.str st))
    (hcp : st.codePoints = cs) :
    ParseStringOutcomeDenotes S s cacheKeys
      (.ok { t with i := close + 1 }) (ModelFused.Step.done p) := by
  have hinvT' : ParserInv S { t with i := close + 1 } :=
    parserInv_set_i hinvT hclose
  refine sd_denotes_ok (S := S) (s := s) (t := { t with i := close + 1 })
    (cacheKeys := cacheKeys) (p := p) (cs := cs) hpval ?_ ?_ ?_ ?_ ?_ ?_
    ?_ hinvT' (some obj) ?_ ?_
  · show close + 1 = p.next
    exact hpnext.symm
  · intro hs
    show t.sawHigh = true
    exact hsaw hs
  · show t.doc = s.doc
    exact hdoc
  · show t.n = s.n
    exact hn
  · show t.refusal = s.refusal
    exact href
  · show t.cacheOn = s.cacheOn
    exact hco
  · intro hck
    show t.keyCache = s.keyCache
    exact hkc hck
  · show ParserRootSlot t.snk (some obj)
    exact hslot
  · refine Or.inl ?_
    show ParserValueDenotes S t.mem t.snk (some obj) p.value
    rw [hpval]
    exact ParserValueDenotes.string obj st cs hcell hcp

private theorem sd_set_i_ok_null {S : Singletons} {s t : ParserState}
    {cacheKeys : Bool} {close : Nat} {p : ModelFused.Parsed s.i}
    {cs : List Nat}
    (hinvT : ParserInv S t)
    (hdoc : t.doc = s.doc) (hn : t.n = s.n) (href : t.refusal = s.refusal)
    (hco : t.cacheOn = s.cacheOn)
    (hsaw : s.sawHigh = true → t.sawHigh = true)
    (hkc : cacheKeys = false → t.keyCache = s.keyCache)
    (hclose : close + 1 ≤ t.n)
    (hpval : p.value = .string cs)
    (hpnext : p.next = close + 1)
    (hslot : ParserRootSlot t.snk none)
    (hpend : t.snk.base.pending ≠ none) :
    ParseStringOutcomeDenotes S s cacheKeys
      (.ok { t with i := close + 1 }) (ModelFused.Step.done p) := by
  have hinvT' : ParserInv S { t with i := close + 1 } :=
    parserInv_set_i hinvT hclose
  refine sd_denotes_ok (S := S) (s := s) (t := { t with i := close + 1 })
    (cacheKeys := cacheKeys) (p := p) (cs := cs) hpval ?_ ?_ ?_ ?_ ?_ ?_
    ?_ hinvT' none ?_ ?_
  · show close + 1 = p.next
    exact hpnext.symm
  · intro hs
    show t.sawHigh = true
    exact hsaw hs
  · show t.doc = s.doc
    exact hdoc
  · show t.n = s.n
    exact hn
  · show t.refusal = s.refusal
    exact href
  · show t.cacheOn = s.cacheOn
    exact hco
  · intro hck
    show t.keyCache = s.keyCache
    exact hkc hck
  · show ParserRootSlot t.snk none
    exact hslot
  · refine Or.inr ?_
    show ParserNullPlaceholder t.snk none
    exact ⟨rfl, hpend⟩

private theorem sd_ascii_construct_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {cacheable cacheKeys : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (hinv : ParserInv S s)
    (hlenBody : len ≤ body.length)
    (hlo : s.i < close + 1) (hhi : close + 1 ≤ s.n)
    {p : ModelFused.Parsed s.i}
    (hstringAt : ModelFused.stringAt s.doc s.i = .done p)
    (hpval : p.value = .string (body.map (fun b => b.toNat)))
    (hpnext : p.next = close + 1) :
    ParseStringOutcomeDenotes S s cacheKeys
      (parseStringPlainConstruct effects s cacheable cacheKeys false close
        bodyStart len body)
      (ModelFused.stringAt s.doc s.i) := by
  unfold parseStringPlainConstruct
  simp only [Bool.false_eq_true, if_false]
  cases hnew : effects.newAscii s body with
  | error f =>
      dsimp only
      cases hpb : effects.pushBuilt s (.error f) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              have hsh := sd_pushBuilt_error_err heff hinv hpb
              rcases hsh with
                ⟨hno, hInv2, hdoc2, hn2, hi2, href2, hsaw2, hco2, hkc2,
                  hmem2, hfrm2, hstack2, hroot2, hHeap2⟩
              have he : ScanError.ofFail f2 = .noMemory := by
                rw [hno]; rfl
              exact sd_denotes_noMemory (S := S) (s := s) (t := s2)
                (cacheKeys := cacheKeys) (e := ScanError.ofFail f2)
                he hi2 hdoc2 hn2 href2 hco2
                (by intro hck; exact hkc2) hInv2
          | ok u =>
              cases u
              dsimp only
              have hsh := sd_pushBuilt_error_ok heff hinv hpb
              rcases hsh with
                ⟨hInv2, hdoc2, hn2, hi2, href2, hsaw2, hco2, hkc2,
                  hroot2, hpend2, hHeap2⟩
              have hhi2 : close + 1 ≤ s2.n := by rw [hn2]; exact hhi
              rw [hstringAt]
              exact sd_set_i_ok_null (S := S) (s := s) (t := s2)
                (cacheKeys := cacheKeys) (close := close) (p := p)
                (cs := body.map (fun b => b.toNat))
                hInv2 hdoc2 hn2 href2 hco2
                (by intro hs; rw [hsaw2]; exact hs)
                (by intro hck; exact hkc2) hhi2 hpval hpnext
                hroot2 hpend2
  | ok pair =>
      obtain ⟨s1, obj⟩ := pair
      dsimp only
      obtain ⟨st, hcell, hkind, hcp, hInv1, hdoc1, hn1, hi1, href1,
        hsaw1, hk1, hco1, hfr1⟩ :=
        sd_newAscii_ok_full (effects := effects) heff hinv hnew
      obtain ⟨hInv1b, hsr1, hpre1, hfresh1⟩ :=
        newAscii_ok_facts (effects := effects) heff hinv hnew
      cases hpb : effects.pushBuilt s1 (.ok obj) with
      | mk s2 res =>
          cases res with
          | error f2 =>
              dsimp only
              have hsh := sd_pushBuilt_ok_err heff hInv1 hpre1 hpb
              rcases hsh with
                ⟨hno, hInv3, hdoc3, hn3, hi3, href3, hsaw3, hco3, hkc3,
                  hmem3, hfrm3, hstack3, hroot3⟩
              have he : ScanError.ofFail f2 = .noMemory := by
                rw [hno]; rfl
              refine sd_denotes_noMemory (S := S) (s := s) (t := s2)
                (cacheKeys := cacheKeys) (e := ScanError.ofFail f2)
                he ?_ ?_ ?_ ?_ ?_ ?_ hInv3
              · rw [hi3, hi1]
              · rw [hdoc3, hdoc1]
              · rw [hn3, hn1]
              · rw [href3, href1]
              · rw [hco3, hco1]
              · intro hck
                rw [hkc3, hk1]
          | ok u =>
              cases u
              dsimp only
              have hsh := sd_pushBuilt_ok_ok heff hInv1 hpre1 hpb
              rcases hsh with
                ⟨hInv2, hdoc2, hn2, hi2, href2, hsaw2, hco2, hkc2,
                  hfrm2, hroot2slot, hinvEq2, hpend2⟩
              have hshape := pushBuilt_ok_shape (S := S)
                (effects := effects) heff (s := s1) (s' := s2)
                (o := obj) (r := .ok ()) hInv1 hpre1 hpb
              rcases hshape with
                ⟨hInv2b, hstack2s, hroot2s, hfrm2s, hrootSlot2s,
                  herr2, hheap2, hown2⟩
              have hdoc2s : s2.doc = s.doc := by rw [hdoc2, hdoc1]
              have hn2s : s2.n = s.n := by rw [hn2, hn1]
              have hi2s : s2.i = s.i := by rw [hi2, hi1]
              have href2s : s2.refusal = s.refusal := by
                rw [href2, href1]
              have hco2s : s2.cacheOn = s.cacheOn := by rw [hco2, hco1]
              have hsaw2s : s2.sawHigh = s.sawHigh := by
                rw [hsaw2, hsaw1]
              have hk2s : s2.keyCache = s.keyCache := by rw [hkc2, hk1]
              have hsawImp2 : s.sawHigh = true → s2.sawHigh = true := by
                intro hs
                rw [hsaw2s]
                exact hs
              have hhi2 : close + 1 ≤ s2.n := by rw [hn2s]; exact hhi
              have hcell2 : CellIs s2.snk.base.refs.inv obj (.str st) := by
                rw [hinvEq2]
                exact hcell
              have hlive2 : s2.snk.base.refs.inv.heap.live obj = true :=
                parserInv_rootSlot_live (S := S) hInv2 hroot2slot
              have hids2 : obj ∉ s2.keyCache.ids := by
                rw [hkc2]
                exact hpre1.2.2
              cases cacheKeys with
              | false =>
                  rw [hstringAt]
                  exact sd_set_i_ok_value (S := S) (s := s) (t := s2)
                    (cacheKeys := false) (close := close) (p := p)
                    (obj := obj) (st := st)
                    (cs := body.map (fun b => b.toNat))
                    hInv2 hdoc2s hn2s href2s hco2s hsawImp2
                    (by intro _; exact hk2s) hhi2 hpval hpnext
                    hroot2slot hcell2 hcp
              | true =>
                  by_cases hcache : cacheable = true
                  · rw [if_pos hcache]
                    by_cases hlenMax : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenMax]
                      let sR : ParserState :=
                        effects.rememberKey s2 body len obj
                      obtain ⟨hInvR, hdocR, hnR, hiR, hrefR, hsawR,
                        hcoR, hkR, hstkR, hrtR, hfrmR, herrR, hHeapR,
                        hOwnR⟩ :=
                        cs_rememberKey_full (effects := effects) heff
                          (s := s2) (bytes := body) (len := len)
                          (obj := obj) hInv2 hlive2
                      have hdocRs : sR.doc = s.doc := by
                        show (effects.rememberKey s2 body len obj).doc =
                          s.doc
                        rw [hdocR, hdoc2s]
                      have hnRs : sR.n = s.n := by
                        show (effects.rememberKey s2 body len obj).n = s.n
                        rw [hnR, hn2s]
                      have hrefRs : sR.refusal = s.refusal := by
                        show (effects.rememberKey s2 body len obj).refusal =
                          s.refusal
                        rw [hrefR, href2s]
                      have hcoRs : sR.cacheOn = s.cacheOn := by
                        show (effects.rememberKey s2 body len obj).cacheOn =
                          s.cacheOn
                        rw [hcoR, hco2s]
                      have hsawRs : sR.sawHigh = s.sawHigh := by
                        show (effects.rememberKey s2 body len obj).sawHigh =
                          s.sawHigh
                        rw [hsawR, hsaw2s]
                      have hsawImpR : s.sawHigh = true →
                          sR.sawHigh = true := by
                        intro hs
                        rw [hsawRs]
                        exact hs
                      have hrootR : ParserRootSlot sR.snk (some obj) := by
                        show ParserRootSlot
                          (effects.rememberKey s2 body len obj).snk (some obj)
                        exact ParserRootSlot.of_eq hfrmR hstkR hrtR
                          hroot2slot
                      have hcellR : CellIs sR.snk.base.refs.inv obj
                          (.str st) := by
                        show CellIs
                          (effects.rememberKey s2 body len obj).snk.base.refs.inv
                          obj (.str st)
                        exact cellIs_of_heap_obj_pres hHeapR hcell2
                      have hliveR : sR.snk.base.refs.inv.heap.live obj =
                          true :=
                        parserInv_rootSlot_live (S := S) hInvR hrootR
                      have hidsR : obj ∉ sR.keyCache.ids := by
                        show obj ∉
                          (effects.rememberKey s2 body len obj).keyCache.ids
                        rw [hkR]
                        exact hids2
                      have hhiR : close + 1 ≤ sR.n := by
                        rw [hnRs]; exact hhi
                      have herrRs : obj ∉ sR.snk.base.refs.inv.errRefs := by
                        show obj ∉
                          (effects.rememberKey s2 body len obj).snk.base.refs.inv.errRefs
                        rw [herrR]
                        exact herr2
                      have hsh4 := cs_cacheStore_full (effects := effects)
                        heff (s := sR) (bytes := body) (len := len)
                        (obj := obj) hInvR hlenBody hliveR herrRs
                      rcases hsh4 with
                        ⟨hInv4, hdoc4, hn4, hi4, href4, hsaw4, hco4,
                          hen4, hmiss4, htorn4, hslen4, htlen4, hstk4,
                          hrt4, hfrm4, hEvict4⟩
                      let sT : ParserState :=
                        effects.cacheStore sR body len obj
                      have hdoc4s : sT.doc = s.doc := by
                        show (effects.cacheStore sR body len obj).doc = s.doc
                        rw [hdoc4, hdocRs]
                      have hn4s : sT.n = s.n := by
                        show (effects.cacheStore sR body len obj).n = s.n
                        rw [hn4, hnRs]
                      have href4s : sT.refusal = s.refusal := by
                        show (effects.cacheStore sR body len obj).refusal =
                          s.refusal
                        rw [href4, hrefRs]
                      have hco4s : sT.cacheOn = s.cacheOn := by
                        show (effects.cacheStore sR body len obj).cacheOn =
                          s.cacheOn
                        rw [hco4, hcoRs]
                      have hsaw4s : sT.sawHigh = s.sawHigh := by
                        show (effects.cacheStore sR body len obj).sawHigh =
                          s.sawHigh
                        rw [hsaw4, hsawRs]
                      have hsawImpT : s.sawHigh = true → sT.sawHigh = true := by
                        intro hs
                        rw [hsaw4s]
                        exact hs
                      have hrootT : ParserRootSlot sT.snk (some obj) := by
                        show ParserRootSlot
                          (effects.cacheStore sR body len obj).snk (some obj)
                        exact ParserRootSlot.of_eq hfrm4 hstk4 hrt4 hrootR
                      have hcellT : CellIs sT.snk.base.refs.inv obj
                          (.str st) := by
                        show CellIs
                          (effects.cacheStore sR body len obj).snk.base.refs.inv
                          obj (.str st)
                        exact sd_cacheStore_slot_preserved heff hInvR
                          hlenBody hliveR herrRs hidsR hcellR
                      have hhiT : close + 1 ≤ sT.n := by
                        rw [hn4s]; exact hhi
                      rw [hstringAt]
                      exact sd_set_i_ok_value (S := S) (s := s) (t := sT)
                        (cacheKeys := true) (close := close) (p := p)
                        (obj := obj) (st := st)
                        (cs := body.map (fun b => b.toNat))
                        hInv4 hdoc4s hn4s href4s hco4s hsawImpT
                        (by intro hck; cases hck) hhiT hpval hpnext
                        hrootT hcellT hcp
                    · rw [if_neg hlenMax]
                      let sR : ParserState :=
                        effects.rememberKey s2 body len obj
                      obtain ⟨hInvR, hdocR, hnR, hiR, hrefR, hsawR,
                        hcoR, hkR, hstkR, hrtR, hfrmR, herrR, hHeapR,
                        hOwnR⟩ :=
                        cs_rememberKey_full (effects := effects) heff
                          (s := s2) (bytes := body) (len := len)
                          (obj := obj) hInv2 hlive2
                      have hdocRs : sR.doc = s.doc := by
                        show (effects.rememberKey s2 body len obj).doc =
                          s.doc
                        rw [hdocR, hdoc2s]
                      have hnRs : sR.n = s.n := by
                        show (effects.rememberKey s2 body len obj).n = s.n
                        rw [hnR, hn2s]
                      have hrefRs : sR.refusal = s.refusal := by
                        show (effects.rememberKey s2 body len obj).refusal =
                          s.refusal
                        rw [hrefR, href2s]
                      have hcoRs : sR.cacheOn = s.cacheOn := by
                        show (effects.rememberKey s2 body len obj).cacheOn =
                          s.cacheOn
                        rw [hcoR, hco2s]
                      have hsawRs : sR.sawHigh = s.sawHigh := by
                        show (effects.rememberKey s2 body len obj).sawHigh =
                          s.sawHigh
                        rw [hsawR, hsaw2s]
                      have hsawImpR : s.sawHigh = true →
                          sR.sawHigh = true := by
                        intro hs
                        rw [hsawRs]
                        exact hs
                      have hrootR : ParserRootSlot sR.snk (some obj) := by
                        show ParserRootSlot
                          (effects.rememberKey s2 body len obj).snk (some obj)
                        exact ParserRootSlot.of_eq hfrmR hstkR hrtR
                          hroot2slot
                      have hcellR : CellIs sR.snk.base.refs.inv obj
                          (.str st) := by
                        show CellIs
                          (effects.rememberKey s2 body len obj).snk.base.refs.inv
                          obj (.str st)
                        exact cellIs_of_heap_obj_pres hHeapR hcell2
                      have hhiR : close + 1 ≤ sR.n := by
                        rw [hnRs]; exact hhi
                      rw [hstringAt]
                      exact sd_set_i_ok_value (S := S) (s := s) (t := sR)
                        (cacheKeys := true) (close := close) (p := p)
                        (obj := obj) (st := st)
                        (cs := body.map (fun b => b.toNat))
                        hInvR hdocRs hnRs hrefRs hcoRs hsawImpR
                        (by intro hck; cases hck) hhiR hpval hpnext
                        hrootR hcellR hcp
                  · rw [if_neg hcache]
                    by_cases hlenMax : len ≤ keyCacheMaxLen
                    · rw [if_pos hlenMax]
                      have hsh4 := cs_cacheStore_full (effects := effects)
                        heff (s := s2) (bytes := body) (len := len)
                        (obj := obj) hInv2 hlenBody hlive2 herr2
                      rcases hsh4 with
                        ⟨hInv4, hdoc4, hn4, hi4, href4, hsaw4, hco4,
                          hen4, hmiss4, htorn4, hslen4, htlen4, hstk4,
                          hrt4, hfrm4, hEvict4⟩
                      have hdoc4s :
                          (effects.cacheStore s2 body len obj).doc = s.doc :=
                        by rw [hdoc4, hdoc2s]
                      have hn4s :
                          (effects.cacheStore s2 body len obj).n = s.n :=
                        by rw [hn4, hn2s]
                      have href4s :
                          (effects.cacheStore s2 body len obj).refusal =
                            s.refusal := by
                        rw [href4, href2s]
                      have hco4s :
                          (effects.cacheStore s2 body len obj).cacheOn =
                            s.cacheOn := by
                        rw [hco4, hco2s]
                      have hsaw4s :
                          (effects.cacheStore s2 body len obj).sawHigh =
                            s.sawHigh := by
                        rw [hsaw4, hsaw2s]
                      have hsawImpT : s.sawHigh = true →
                          (effects.cacheStore s2 body len obj).sawHigh =
                            true := by
                        intro hs
                        rw [hsaw4s]
                        exact hs
                      have hrootT : ParserRootSlot
                          (effects.cacheStore s2 body len obj).snk
                          (some obj) :=
                        ParserRootSlot.of_eq hfrm4 hstk4 hrt4 hroot2slot
                      have hcellT : CellIs
                          (effects.cacheStore s2 body len obj).snk.base.refs.inv
                          obj (.str st) :=
                        sd_cacheStore_slot_preserved heff hInv2 hlenBody
                          hlive2 herr2 hids2 hcell2
                      have hhiT : close + 1 ≤
                          (effects.cacheStore s2 body len obj).n := by
                        rw [hn4s]; exact hhi
                      rw [hstringAt]
                      exact sd_set_i_ok_value (S := S) (s := s)
                        (t := effects.cacheStore s2 body len obj)
                        (cacheKeys := true) (close := close) (p := p)
                        (obj := obj) (st := st)
                        (cs := body.map (fun b => b.toNat))
                        hInv4 hdoc4s hn4s href4s hco4s hsawImpT
                        (by intro hck; cases hck) hhiT hpval hpnext
                        hrootT hcellT hcp
                    · rw [if_neg hlenMax]
                      rw [hstringAt]
                      exact sd_set_i_ok_value (S := S) (s := s) (t := s2)
                        (cacheKeys := true) (close := close) (p := p)
                        (obj := obj) (st := st)
                        (cs := body.map (fun b => b.toNat))
                        hInv2 hdoc2s hn2s href2s hco2s hsawImp2
                        (by intro hck; cases hck) hhi2 hpval hpnext
                        hroot2slot hcell2 hcp

private theorem sd_parseStringPlainConstruct_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {cacheable cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (hinv : ParserInv S s)
    (hspecial : ModelFused.hasSpecial s.doc bodyStart close = false)
    (hfind : ModelFused.findClose s.doc s.i = some close)
    (hbodyStart : bodyStart = s.i + 1)
    (hhi : close + 1 ≤ s.n)
    (hlenBody : len ≤ body.length)
    (hbodyEq : body = parserBodyBytes s bodyStart close)
    (hascii : high = false → ∀ k, bodyStart ≤ k → k < close →
      (parserDocByte s k).toNat < 0x80) :
    ParseStringOutcomeDenotes S s cacheKeys
      (parseStringPlainConstruct effects s cacheable cacheKeys high close
        bodyStart len body)
      (ModelFused.stringAt s.doc s.i) := by
  cases high with
  | true =>
      unfold parseStringPlainConstruct
      simp only [if_true]
      cases hs : parseStringHighSource effects s bodyStart close cacheKeys with
      | ok t =>
          dsimp only
          have hh := sd_parseStringHighSource_denotes (effects := effects)
            heff (s := s) (bodyStart := bodyStart) (close := close)
            (cacheKeys := cacheKeys) hinv hspecial hfind hbodyStart hhi
          rw [hs] at hh
          exact hh
      | error t e =>
          dsimp only
          have hh := sd_parseStringHighSource_denotes (effects := effects)
            heff (s := s) (bodyStart := bodyStart) (close := close)
            (cacheKeys := cacheKeys) hinv hspecial hfind hbodyStart hhi
          rw [hs] at hh
          exact hh
      | outOfFuel t =>
          dsimp only
          have hh := sd_parseStringHighSource_denotes (effects := effects)
            heff (s := s) (bodyStart := bodyStart) (close := close)
            (cacheKeys := cacheKeys) hinv hspecial hfind hbodyStart hhi
          rw [hs] at hh
          exact False.elim hh
  | false =>
      unfold parseStringPlainConstruct
      simp only [Bool.false_eq_true, if_false]
      have hspecialS : ModelFused.hasSpecial s.doc (s.i + 1) close = false := by
        rw [← hbodyStart]
        exact hspecial
      have hfcFrom : ModelFused.findCloseFrom (s.doc.drop (s.i + 1)).toList
          (s.i + 1) = some close := by
        simpa [ModelFused.findClose] using hfind
      have hstart0 : s.i + 1 ≤ close :=
        ModelFused.findCloseFrom_ge (s.doc.drop (s.i + 1)).toList (s.i + 1)
          close hfcFrom
      have hstart : bodyStart ≤ close := by omega
      have hlo : s.i < close + 1 := by omega
      have hcloseLe : close ≤ s.n := by omega
      have hdoc : s.n = s.doc.size := hinv.docShape
      have hlt := hascii rfl
      have hm := sd_plain_ascii_model hdoc hstart hcloseLe hlt
      have hdecBody : ModelFused.decodeBody s.doc bodyStart close =
          some (body.map (fun b => b.toNat)) := by
        rw [hbodyEq]
        exact hm.1
      have hbn : ModelFused.bodyNonchar s.doc bodyStart close = none := hm.2
      have hdecBodyS : ModelFused.decodeBody s.doc (s.i + 1) close =
          some (body.map (fun b => b.toNat)) := by
        rw [← hbodyStart]
        exact hdecBody
      have hbnS : ModelFused.bodyNonchar s.doc (s.i + 1) close = none := by
        rw [← hbodyStart]
        exact hbn
      have hstringAt := sd_stringAt_plain_done (bs := s.doc) (q := s.i)
        (close := close) (cs := body.map (fun b => b.toNat))
        (hfind := hfind) (hspecial := hspecialS)
        (hdec := hdecBodyS) (hbn := hbnS)
      rcases hstringAt with ⟨p, hstrEq, hpval, hpnext⟩
      exact sd_ascii_construct_denotes (effects := effects)
        (s := s) (cacheable := cacheable) (cacheKeys := cacheKeys)
        (close := close) (bodyStart := bodyStart) (len := len)
        (body := body) (p := p) heff hinv hlenBody hlo hhi
        hstrEq hpval hpnext

private def ParserCacheLookupHitAgree (S : Singletons)
    (effects : ParserStringEffects S) (s : ParserState) : Prop :=
  ∀ (bytes : List UInt8) (len : Nat) (key : ObjId) (st st' : ParserState),
    st.snk.base.refs.inv.heap = s.snk.base.refs.inv.heap →
    st.keyCache = s.keyCache →
    effects.cacheLookup st bytes len = (some key, st') →
    ∃ (c : HeapObject) (ps : PyStr),
      s.snk.base.refs.inv.heap.lookup key = some c ∧
      c.obj = .str ps ∧
      parserKeyBytesCodePoints? (bytes.take len) = some ps.codePoints ∧
      ModelFused.bodyNonchar (ByteString.literal (bytes.take len)) 0 len = none

private theorem ParserCacheLookupHitAgree.of_agreement {S : Singletons}
    {effects : ParserStringEffects S} {s0 s1 : ParserState}
    (h : ParserCacheStringHitAgreement S effects s0)
    (hheap : s1.snk.base.refs.inv.heap = s0.snk.base.refs.inv.heap)
    (hkc : s1.keyCache = s0.keyCache) :
    ParserCacheLookupHitAgree S effects s1 := by
  intro bytes len key st st' hstHeap hstKc hlookup
  have hstHeap0 : st.snk.base.refs.inv.heap =
      s0.snk.base.refs.inv.heap := by rw [hstHeap, hheap]
  have hstKc0 : st.keyCache = s0.keyCache := by rw [hstKc, hkc]
  rcases h.1 bytes len key st st' hstHeap0 hstKc0 hlookup with
    ⟨c, ps, hlook, hobj, hpts, hbn⟩
  refine ⟨c, ps, ?_, hobj, hpts, hbn⟩
  rw [hheap]
  exact hlook

private def sd_castStep {q q' : Nat} (h : q' = q) :
    ModelFused.Step (ModelFused.Parsed q') →
      ModelFused.Step (ModelFused.Parsed q)
  | .done p =>
      .done { value := p.value, next := p.next, consumed := (by rw [← h]; exact p.consumed) }
  | .bad rr => .bad rr
  | .depth o => .depth o
  | .exhausted => .exhausted

private theorem sd_castStep_stringAt {bs bs' : Bytes} {q q' : Nat}
    (hdoc : bs' = bs) (hi : q' = q) :
    sd_castStep hi (ModelFused.stringAt bs' q') =
      ModelFused.stringAt bs q := by
  subst bs'
  subst q'
  cases hst : ModelFused.stringAt bs q with
  | done p =>
      unfold sd_castStep
      rfl
  | bad rr =>
      unfold sd_castStep
      rfl
  | depth o =>
      unfold sd_castStep
      rfl
  | exhausted =>
      unfold sd_castStep
      rfl

private theorem sd_denotes_congr_base_true {S : Singletons}
    {s s' : ParserState} {r : ScanOutcome ParserState}
    (hdoc : s'.doc = s.doc) (hn : s'.n = s.n) (hi : s'.i = s.i)
    (href : s'.refusal = s.refusal) (hco : s'.cacheOn = s.cacheOn)
    (hsawEq : s'.sawHigh = s.sawHigh)
    (h : ParseStringOutcomeDenotes S s' true r
      (ModelFused.stringAt s'.doc s'.i)) :
    ParseStringOutcomeDenotes S s true r (ModelFused.stringAt s.doc s.i) := by
  have hmEq := sd_castStep_stringAt (bs' := s'.doc) (bs := s.doc)
    (q' := s'.i) (q := s.i) hdoc hi
  rw [← hmEq]
  rcases sd_stringAt_done_or_bad (bs := s'.doc) (q := s'.i) with
    ⟨p, hp⟩ | ⟨rr, hrr⟩
  · rw [hp] at h
    rw [hp]
    simp only [sd_castStep]
    unfold ParseStringOutcomeDenotes at h ⊢
    cases r with
    | ok t =>
        dsimp only at h ⊢
        rcases h with ⟨hv, hi1, hsaw, hdoc1, hn1, href1, hco1, hkc1,
          hinvT, hden⟩
        refine ⟨hv, hi1, ?_, ?_, ?_, ?_, ?_, ?_, hinvT, hden⟩
        · intro hs
          apply hsaw
          rw [hsawEq]
          exact hs
        · rw [hdoc1, hdoc]
        · rw [hn1, hn]
        · rw [href1, href]
        · rw [hco1, hco]
        · intro hck
          cases hck
    | error t e =>
        cases e with
        | noMemory =>
            rcases h with ⟨hi1, hdoc1, hn1, href1, hco1, hkc1, hinvT⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hinvT⟩
            · rw [hi1]
              exact hi
            · rw [hdoc1, hdoc]
            · rw [hn1, hn]
            · rw [href1, href]
            · rw [hco1, hco]
            · intro hck
              cases hck
        | refused => simp at h
        | pyError => simp at h
        | badTape => simp at h
        | other err => simp at h
    | outOfFuel t => simp at h
  · rw [hrr] at h
    rw [hrr]
    simp only [sd_castStep]
    unfold ParseStringOutcomeDenotes at h ⊢
    cases r with
    | ok t => simp at h
    | error t e =>
        cases e with
        | noMemory =>
            rcases h with ⟨hi1, hdoc1, hn1, href1, hco1, hkc1, hinvT⟩
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hinvT⟩
            · rw [hi1]
              exact hi
            · rw [hdoc1, hdoc]
            · rw [hn1, hn]
            · rw [href1, href]
            · rw [hco1, hco]
            · intro hck
              cases hck
        | refused =>
            rcases h with ⟨_, href1, hdoc1, hn1, hi1, hco1, hkc1⟩
            refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [href1]
              unfold parserRefusalOfModel
              rw [hn]
            · rw [hdoc1, hdoc]
            · rw [hn1, hn]
            · rw [hi1]
              exact hi
            · rw [hco1, hco]
            · intro hck
              cases hck
        | pyError => simp at h
        | badTape => simp at h
        | other err => simp at h
    | outOfFuel t => simp at h

private theorem sd_parseStringPlainAfterFind_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s1 : ParserState} {cacheable cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (hinv1 : ParserInv S s1)
    (hspecial : ModelFused.hasSpecial s1.doc bodyStart close = false)
    (hfind : ModelFused.findClose s1.doc s1.i = some close)
    (hbodyStart : bodyStart = s1.i + 1)
    (hhi : close + 1 ≤ s1.n)
    (hlenExact : len = body.length)
    (hbodyEq : body = parserBodyBytes s1 bodyStart close)
    (hascii : high = false → ∀ k, bodyStart ≤ k → k < close →
      (parserDocByte s1 k).toNat < 0x80)
    (hlookupAgree : ParserCacheLookupHitAgree S effects s1) :
    ParseStringOutcomeDenotes S s1 cacheKeys
      (parseStringPlainAfterFind effects s1 cacheable cacheKeys high close
        bodyStart len body)
      (ModelFused.stringAt s1.doc s1.i) := by
  unfold parseStringPlainAfterFind
  dsimp only
  have hlenBody : len ≤ body.length := by omega
  by_cases hgate :
      (cacheKeys && !high && decide (len ≤ keyCacheMaxLen)) = true
  · simp only [if_pos hgate]
    have hckT : cacheKeys = true := by
      cases cacheKeys <;> simp_all
    subst cacheKeys
    have hhigh : high = false := by
      cases high <;> simp_all
    subst high
    have hlenMax : len ≤ keyCacheMaxLen := by
      simpa using hgate
    cases hkl : effects.cacheLookup s1 body len with
    | mk opt s2 =>
        dsimp only
        have hcl := cs_cacheLookup_full (S := S) (effects := effects) heff
          (s := s1) (bytes := body) (len := len) hinv1 hlenBody
        dsimp only at hcl
        rw [hkl] at hcl
        dsimp only at hcl
        rcases hcl with
          ⟨hInv2, hdoc2, hn2, hi2, href2, hsaw2, hco2, hsnk2, hmem2,
            hsingle2, htable2, hids2, htorn2, hen2, hmemKey2, hheap2⟩
        cases opt with
        | none =>
            have hspecial2 : ModelFused.hasSpecial s2.doc bodyStart close =
                false := by
              rw [hdoc2]
              exact hspecial
            have hfind2 : ModelFused.findClose s2.doc s2.i = some close := by
              rw [hdoc2, hi2]
              exact hfind
            have hbodyStart2 : bodyStart = s2.i + 1 := by
              rw [hi2]
              exact hbodyStart
            have hhi2 : close + 1 ≤ s2.n := by
              rw [hn2]
              exact hhi
            have hbodyEq2 : body = parserBodyBytes s2 bodyStart close := by
              simpa [parserBodyBytes, hdoc2] using hbodyEq
            have hascii2 : (false : Bool) = false → ∀ k, bodyStart ≤ k →
                k < close → (parserDocByte s2 k).toNat < 0x80 := by
              intro _ k hk1 hk2
              have h := hascii rfl k hk1 hk2
              simpa [parserDocByte, hdoc2] using h
            have hcons := sd_parseStringPlainConstruct_denotes
              (effects := effects) (s := s2) (cacheable := cacheable)
              (cacheKeys := true) (high := false) (close := close)
              (bodyStart := bodyStart) (len := len) (body := body)
              heff hInv2 hspecial2 hfind2 hbodyStart2 hhi2 hlenBody
              hbodyEq2 hascii2
            exact sd_denotes_congr_base_true hdoc2 hn2 hi2 href2 hco2
              hsaw2 hcons
        | some key =>
            rcases hlookupAgree body len key s1 s2 rfl rfl
                (by simpa using hkl) with
              ⟨c, ps, hlookKey, hcobj, hptsBody, hbnBody⟩
            have hliveOld : s1.snk.base.refs.inv.heap.live key = true :=
              hinv1.keyCacheValid.live key (hmemKey2 key rfl)
            have hliveKey : s2.snk.base.refs.inv.heap.live key = true := by
              rw [hsnk2]
              exact hliveOld
            have htakeBody : body.take len = body := by
              rw [hlenExact]
              exact List.take_length
            have hptsRaw := hptsBody
            rw [htakeBody] at hptsRaw
            unfold parserKeyBytesCodePoints? at hptsRaw
            have hfcFrom : ModelFused.findCloseFrom
                (s1.doc.drop (s1.i + 1)).toList (s1.i + 1) = some close := by
              simpa [ModelFused.findClose] using hfind
            have hstart0 : s1.i + 1 ≤ close :=
              ModelFused.findCloseFrom_ge
                (s1.doc.drop (s1.i + 1)).toList (s1.i + 1) close hfcFrom
            have hstart : bodyStart ≤ close := by omega
            have hcloseLe : close ≤ s1.n := by omega
            have hdoc : s1.n = s1.doc.size := hinv1.docShape
            have hbodyLen : body.length = close - bodyStart := by
              rw [hbodyEq]
              exact parserBodyBytes_length_local hdoc hstart hcloseLe
            have hdecLit : ModelFused.decodeBody
                (ByteString.literal
                  (parserBodyBytes s1 bodyStart close)) 0
                (close - bodyStart) = some ps.codePoints := by
              have hp2 := hptsRaw
              rw [hbodyEq] at hp2
              rw [show (parserBodyBytes s1 bodyStart close).length =
                close - bodyStart from
                  parserBodyBytes_length_local hdoc hstart hcloseLe] at hp2
              exact hp2
            have hdecDoc : ModelFused.decodeBody s1.doc bodyStart close =
                some ps.codePoints := by
              rw [← decodeBody_parserBodyBytes_eq (s := s1) hstart hdoc
                hcloseLe]
              exact hdecLit
            have hbnLit : ModelFused.bodyNonchar (ByteString.literal body) 0
                body.length = none := by
              have hb := hbnBody
              rw [htakeBody] at hb
              rw [← hlenExact]
              exact hb
            have hslice : ((s1.doc.drop bodyStart).take
                (close - bodyStart)).toList = body := by
              show parserBodyBytes s1 bodyStart close = body
              exact hbodyEq.symm
            have hbnDoc : ModelFused.bodyNonchar s1.doc bodyStart close =
                none :=
              sd_bodyNonchar_of_literal_none (bs := s1.doc)
                (lo := bodyStart) (to := close) (l := body) hslice hbnLit
            have hspecialS : ModelFused.hasSpecial s1.doc (s1.i + 1) close =
                false := by
              rw [← hbodyStart]
              exact hspecial
            have hdecDocS : ModelFused.decodeBody s1.doc (s1.i + 1) close =
                some ps.codePoints := by
              rw [← hbodyStart]
              exact hdecDoc
            have hbnDocS : ModelFused.bodyNonchar s1.doc (s1.i + 1) close =
                none := by
              rw [← hbodyStart]
              exact hbnDoc
            have hmodel := sd_stringAt_plain_done (bs := s1.doc)
              (q := s1.i) (close := close) (cs := ps.codePoints)
              (hfind := hfind) (hspecial := hspecialS)
              (hdec := hdecDocS) (hbn := hbnDocS)
            rcases hmodel with ⟨p, hstrEq, hpval, hpnext⟩
            cases hpc : effects.pushCached s2 key with
            | mk sP res =>
                cases res with
                | error f =>
                    simp only [hpc]
                    have hsh := pushCached_shape (S := S)
                      (effects := effects) heff (s := s2) (s' := sP)
                      (obj := key) (res := .error f) hInv2 hliveKey hpc
                    rcases hsh with ⟨hno, hsPeq, hfrmP, hheapP⟩
                    have he : ScanError.ofFail f = .noMemory := by
                      rw [hno]; rfl
                    have hiErr : sP.i = s1.i := by
                      rw [hsPeq, hi2]
                    have hdocErr : sP.doc = s1.doc := by
                      rw [hsPeq, hdoc2]
                    have hnErr : sP.n = s1.n := by
                      rw [hsPeq, hn2]
                    have hrefErr : sP.refusal = s1.refusal := by
                      rw [hsPeq, href2]
                    have hcoErr : sP.cacheOn = s1.cacheOn := by
                      rw [hsPeq, hco2]
                    have hInvErr : ParserInv S sP := by
                      rw [hsPeq]
                      exact hInv2
                    refine sd_denotes_noMemory (S := S) (s := s1) (t := sP)
                      (cacheKeys := true) (e := ScanError.ofFail f) he
                      hiErr hdocErr hnErr hrefErr hcoErr ?_ hInvErr
                    intro hck
                    cases hck
                | ok u =>
                    cases u
                    simp only [hpc]
                    have hsh := pushCached_shape (S := S)
                      (effects := effects) heff (s := s2) (s' := sP)
                      (obj := key) (res := .ok ()) hInv2 hliveKey hpc
                    rcases hsh with
                      ⟨hInvP, hstkP, hrtP, hfrmP, hrootP, hheapP⟩
                    have hfrP := cs_pushCached_frame (effects := effects)
                      heff (s := s2) (s' := sP) (obj := key)
                      (res := .ok ()) hInv2 hliveKey hpc
                    rcases hfrP with
                      ⟨hInvPb, hfrmPb, hdocP, hnP, hiP, hrefP, hsawP,
                        hcoP, hkP⟩
                    have hdocPs : sP.doc = s1.doc := by
                      rw [hdocP, hdoc2]
                    have hnPs : sP.n = s1.n := by rw [hnP, hn2]
                    have hiPs : sP.i = s1.i := by rw [hiP, hi2]
                    have hrefPs : sP.refusal = s1.refusal := by
                      rw [hrefP, href2]
                    have hcoPs : sP.cacheOn = s1.cacheOn := by
                      rw [hcoP, hco2]
                    have hsawPs : sP.sawHigh = s1.sawHigh := by
                      rw [hsawP, hsaw2]
                    have hsawImpP : s1.sawHigh = true → sP.sawHigh = true := by
                      intro hs
                      rw [hsawPs]
                      exact hs
                    have hlookS2 : s2.snk.base.refs.inv.heap.lookup key =
                        some c := by
                      rw [hsnk2]
                      exact hlookKey
                    have hcellS2 : CellIs s2.snk.base.refs.inv key
                        (.str ps) := ⟨c, hlookS2, hcobj⟩
                    have hcellP : CellIs sP.snk.base.refs.inv key
                        (.str ps) :=
                      cellIs_of_heap_obj_pres hheapP hcellS2
                    have hhiP : close + 1 ≤ sP.n := by
                      rw [hnPs]; exact hhi
                    cases cacheable with
                    | false =>
                        rw [hstrEq]
                        exact sd_set_i_ok_value (S := S) (s := s1)
                          (t := sP) (cacheKeys := true) (close := close)
                          (p := p) (obj := key) (st := ps)
                          (cs := ps.codePoints)
                          hInvP hdocPs hnPs hrefPs hcoPs hsawImpP
                          (by intro hck; cases hck) hhiP hpval hpnext
                          hrootP hcellP rfl
                    | true =>
                        have hliveP : sP.snk.base.refs.inv.heap.live key =
                            true :=
                          parserInv_rootSlot_live (S := S) hInvP hrootP
                        obtain ⟨hInvR, hdocR, hnR, hiR, hrefR, hsawR,
                          hcoR, hkR, hstkR, hrtR, hfrmR, herrR, hHeapR,
                          hOwnR⟩ :=
                          cs_rememberKey_full (effects := effects) heff
                            (s := sP) (bytes := body) (len := len)
                            (obj := key) hInvP hliveP
                        have hdocRs : (effects.rememberKey sP body len key).doc
                            = s1.doc := by
                          rw [hdocR, hdocPs]
                        have hnRs : (effects.rememberKey sP body len key).n =
                            s1.n := by
                          rw [hnR, hnPs]
                        have hrefRs :
                            (effects.rememberKey sP body len key).refusal =
                              s1.refusal := by
                          rw [hrefR, hrefPs]
                        have hcoRs :
                            (effects.rememberKey sP body len key).cacheOn =
                              s1.cacheOn := by
                          rw [hcoR, hcoPs]
                        have hsawRs :
                            (effects.rememberKey sP body len key).sawHigh =
                              s1.sawHigh := by
                          rw [hsawR, hsawPs]
                        have hsawImpR : s1.sawHigh = true →
                            (effects.rememberKey sP body len key).sawHigh =
                              true := by
                          intro hs
                          rw [hsawRs]
                          exact hs
                        have hrootR : ParserRootSlot
                            (effects.rememberKey sP body len key).snk
                            (some key) :=
                          ParserRootSlot.of_eq hfrmR hstkR hrtR hrootP
                        have hcellR : CellIs
                            (effects.rememberKey sP body len key).snk.base.refs.inv
                            key (.str ps) :=
                          cellIs_of_heap_obj_pres hHeapR hcellP
                        have hhiR : close + 1 ≤
                            (effects.rememberKey sP body len key).n := by
                          rw [hnRs]; exact hhi
                        rw [hstrEq]
                        exact sd_set_i_ok_value (S := S) (s := s1)
                          (t := effects.rememberKey sP body len key)
                          (cacheKeys := true) (close := close) (p := p)
                          (obj := key) (st := ps) (cs := ps.codePoints)
                          hInvR hdocRs hnRs hrefRs hcoRs hsawImpR
                          (by intro hck; cases hck) hhiR hpval hpnext
                          hrootR hcellR rfl
  · simp only [if_neg hgate]
    exact sd_parseStringPlainConstruct_denotes (effects := effects)
      (s := s1) (cacheable := cacheable) (cacheKeys := cacheKeys)
      (high := high) (close := close) (bodyStart := bodyStart)
      (len := len) (body := body) heff hinv1 hspecial hfind hbodyStart
      hhi hlenBody hbodyEq hascii

private theorem sd_parseStringPlainSource_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s0 : ParserState} {cacheKeys high : Bool}
    {close bodyStart len : Nat} {body : List UInt8}
    (hinv0 : ParserInv S s0)
    (hspecial : ModelFused.hasSpecial s0.doc bodyStart close = false)
    (hfind : ModelFused.findClose s0.doc s0.i = some close)
    (hbodyStart : bodyStart = s0.i + 1)
    (hhi : close + 1 ≤ s0.n)
    (hlenExact : len = body.length)
    (hbodyEq : body = parserBodyBytes s0 bodyStart close)
    (hascii : high = false → ∀ k, bodyStart ≤ k → k < close →
      (parserDocByte s0 k).toNat < 0x80)
    (hcacheContent : ParserKeyCacheContent s0)
    (hcacheHit : ParserCacheStringHitAgreement S effects s0) :
    ParseStringOutcomeDenotes S s0 cacheKeys
      (parseStringPlainSource effects s0 cacheKeys high close bodyStart len
        body)
      (ModelFused.stringAt s0.doc s0.i) := by
  unfold parseStringPlainSource
  dsimp only
  have hlenBody : len ≤ body.length := by omega
  have hlookup0 : ParserCacheLookupHitAgree S effects s0 :=
    ParserCacheLookupHitAgree.of_agreement hcacheHit rfl rfl
  cases cacheKeys with
  | false =>
      exact sd_parseStringPlainAfterFind_denotes (effects := effects)
        (s1 := s0) (cacheable := false) (cacheKeys := false)
        (high := high) (close := close) (bodyStart := bodyStart)
        (len := len) (body := body) heff hinv0 hspecial hfind
        hbodyStart hhi hlenExact hbodyEq hascii hlookup0
  | true =>
      simp only [if_pos (show (true : Bool) = true from rfl), if_true]
      by_cases husable :
          ((decide (len ≤ keyCacheMaxKey) && parserCacheUsable s0) = true)
      · rw [if_pos husable]
        cases hfk : FusedFindKeyDenotes s0.snk.base body len with
        | mk opt bstate =>
            try dsimp only
            generalize hs1 :
                ({ s0 with snk := { s0.snk with base := bstate } } :
                  ParserState) = s1
            have hfkSnd : bstate =
                (FusedFindKeyDenotes s0.snk.base body len).2 :=
              (congrArg Prod.snd hfk).symm
            have hfkFst : opt =
                (FusedFindKeyDenotes s0.snk.base body len).1 :=
              (congrArg Prod.fst hfk).symm
            have hsEq : s1 =
                { s0 with snk := { s0.snk with base :=
                  (FusedFindKeyDenotes s0.snk.base body len).2 } } := by
              rw [← hs1]
              exact congrArg (fun b => ({ s0 with snk :=
                { s0.snk with base := b } } : ParserState)) hfkSnd
            have hf := fusedFindKey_parserInv (S := S) (s := s0)
              hinv0 body len
            dsimp only at hf
            rcases hf with ⟨hinv1Exp, hsr1Exp, hliveExp⟩
            have hinv1 : ParserInv S s1 := by
              simpa [hsEq] using hinv1Exp
            have hliveOpt : ∀ key : ObjId, opt = some key →
                s1.snk.base.refs.inv.heap.live key = true := by
              intro key hkey
              have hkey' :
                  (FusedFindKeyDenotes s0.snk.base body len).1 = some key := by
                rw [← hfkFst]
                exact hkey
              have hl := hliveExp key hkey'
              simpa [hsEq] using hl
            have hdoc10 : s1.doc = s0.doc := by rw [hsEq]
            have hn10 : s1.n = s0.n := by rw [hsEq]
            have hi10 : s1.i = s0.i := by rw [hsEq]
            have href10 : s1.refusal = s0.refusal := by rw [hsEq]
            have hco10 : s1.cacheOn = s0.cacheOn := by rw [hsEq]
            have hsaw10 : s1.sawHigh = s0.sawHigh := by rw [hsEq]
            have hk10 : s1.keyCache = s0.keyCache := by rw [hsEq]
            have hrefs1 : s1.snk.base.refs = s0.snk.base.refs := by
              rw [hsEq]
              exact FusedFindKeyDenotes_refs_eq s0.snk.base body len
            have hheap1 : s1.snk.base.refs.inv.heap =
                s0.snk.base.refs.inv.heap := by rw [hrefs1]
            cases opt with
            | some key =>
                dsimp only
                have hfindKey :
                    (FusedFindKeyDenotes s0.snk.base body len).1 =
                      some key := hfkFst.symm
                rcases hcacheHit.2 body len key hfindKey with
                  ⟨e, hmemKc, heObj, heLen, heBytes, hbnE⟩
                rcases hmemKc with ⟨kc, hkcState, hmemSlots⟩
                rcases hcacheContent with ⟨hsingle0, htable0, hlocal0⟩
                have hlocal0' : ∀ e : KeyEntry,
                    e ∈ kc.slots.filterMap id →
                      ∃ (c : HeapObject) (ps : PyStr),
                        s0.snk.base.refs.inv.heap.lookup e.obj = some c ∧
                        c.obj = .str ps ∧
                        parserKeyBytesCodePoints? (e.bytes.take e.len) =
                          some ps.codePoints ∧
                        ModelFused.bodyNonchar
                          (ByteString.literal (e.bytes.take e.len)) 0
                          e.len = none := by
                  simpa [hkcState] using hlocal0
                rcases hlocal0' e hmemSlots with
                  ⟨c, ps, hlookE, hobj, hptsE, hbnLoc⟩
                have hlookKey : s0.snk.base.refs.inv.heap.lookup key =
                    some c := by
                  rw [← heObj]
                  exact hlookE
                have htakeBody : body.take len = body := by
                  rw [hlenExact]
                  exact List.take_length
                have hptsBody : parserKeyBytesCodePoints? (body.take len) =
                    some ps.codePoints := by
                  rw [← heBytes, ← heLen]
                  exact hptsE
                have hptsRaw := hptsBody
                rw [htakeBody] at hptsRaw
                unfold parserKeyBytesCodePoints? at hptsRaw
                have hfcFrom0 : ModelFused.findCloseFrom
                    (s0.doc.drop (s0.i + 1)).toList (s0.i + 1) =
                    some close := by
                  simpa [ModelFused.findClose] using hfind
                have hstart0 : s0.i + 1 ≤ close :=
                  ModelFused.findCloseFrom_ge
                    (s0.doc.drop (s0.i + 1)).toList (s0.i + 1) close
                    hfcFrom0
                have hstart : bodyStart ≤ close := by omega
                have hcloseLe : close ≤ s0.n := by omega
                have hdoc0 : s0.n = s0.doc.size := hinv0.docShape
                have hbodyLen : body.length = close - bodyStart := by
                  rw [hbodyEq]
                  exact parserBodyBytes_length_local hdoc0 hstart hcloseLe
                have hdecLit : ModelFused.decodeBody
                    (ByteString.literal
                      (parserBodyBytes s0 bodyStart close)) 0
                    (close - bodyStart) = some ps.codePoints := by
                  have hp2 := hptsRaw
                  rw [hbodyEq] at hp2
                  rw [show (parserBodyBytes s0 bodyStart close).length =
                    close - bodyStart from
                      parserBodyBytes_length_local hdoc0 hstart hcloseLe] at hp2
                  exact hp2
                have hdecDoc : ModelFused.decodeBody s0.doc bodyStart close =
                    some ps.codePoints := by
                  rw [← decodeBody_parserBodyBytes_eq (s := s0) hstart hdoc0
                    hcloseLe]
                  exact hdecLit
                have hbnLit : ModelFused.bodyNonchar
                    (ByteString.literal body) 0 body.length = none := by
                  have hb := hbnE
                  rw [htakeBody] at hb
                  rw [← hlenExact]
                  exact hb
                have hslice : ((s0.doc.drop bodyStart).take
                    (close - bodyStart)).toList = body := by
                  show parserBodyBytes s0 bodyStart close = body
                  exact hbodyEq.symm
                have hbnDoc : ModelFused.bodyNonchar s0.doc bodyStart close =
                    none :=
                  sd_bodyNonchar_of_literal_none (bs := s0.doc)
                    (lo := bodyStart) (to := close) (l := body)
                    hslice hbnLit
                have hspecialS : ModelFused.hasSpecial s0.doc
                    (s0.i + 1) close = false := by
                  rw [← hbodyStart]
                  exact hspecial
                have hmodel := sd_stringAt_plain_done (bs := s0.doc)
                  (q := s0.i) (close := close) (cs := ps.codePoints)
                  (hfind := hfind) (hspecial := hspecialS)
                  (hdec := by simpa [hbodyStart] using hdecDoc)
                  (hbn := by simpa [hbodyStart] using hbnDoc)
                rcases hmodel with ⟨p, hstrEq, hpval, hpnext⟩
                have hliveKey :
                    s1.snk.base.refs.inv.heap.live key = true :=
                  hliveOpt key rfl
                cases hpc : effects.pushCached s1 key with
                | mk sP res =>
                    cases res with
                    | error f =>
                        dsimp only
                        have hsh := pushCached_shape (S := S)
                          (effects := effects) heff (s := s1) (s' := sP)
                          (obj := key) (res := .error f) hinv1 hliveKey hpc
                        rcases hsh with ⟨hno, hsPeq, hfrmP, hheapP⟩
                        have he : ScanError.ofFail f = .noMemory := by
                          rw [hno]; rfl
                        have hiErr : sP.i = s0.i := by
                          rw [hsPeq, hi10]
                        have hdocErr : sP.doc = s0.doc := by
                          rw [hsPeq, hdoc10]
                        have hnErr : sP.n = s0.n := by
                          rw [hsPeq, hn10]
                        have hrefErr : sP.refusal = s0.refusal := by
                          rw [hsPeq, href10]
                        have hcoErr : sP.cacheOn = s0.cacheOn := by
                          rw [hsPeq, hco10]
                        have hInvErr : ParserInv S sP := by
                          rw [hsPeq]
                          exact hinv1
                        refine sd_denotes_noMemory (S := S) (s := s0)
                          (t := sP) (cacheKeys := true)
                          (e := ScanError.ofFail f) he
                          hiErr hdocErr hnErr hrefErr hcoErr ?_ hInvErr
                        intro hck
                        cases hck
                    | ok u =>
                        cases u
                        dsimp only
                        have hsh := pushCached_shape (S := S)
                          (effects := effects) heff (s := s1) (s' := sP)
                          (obj := key) (res := .ok ()) hinv1 hliveKey hpc
                        rcases hsh with
                          ⟨hInvP, hstkP, hrtP, hfrmP, hrootP, hheapP⟩
                        have hfrP := cs_pushCached_frame (effects := effects)
                          heff (s := s1) (s' := sP) (obj := key)
                          (res := .ok ()) hinv1 hliveKey hpc
                        rcases hfrP with
                          ⟨hInvPb, hfrmPb, hdocP, hnP, hiP, hrefP, hsawP,
                            hcoP, hkP⟩
                        have hdocPs : sP.doc = s0.doc := by
                          rw [hdocP, hdoc10]
                        have hnPs : sP.n = s0.n := by rw [hnP, hn10]
                        have hrefPs : sP.refusal = s0.refusal := by
                          rw [hrefP, href10]
                        have hcoPs : sP.cacheOn = s0.cacheOn := by
                          rw [hcoP, hco10]
                        have hsawPs : sP.sawHigh = s0.sawHigh := by
                          rw [hsawP, hsaw10]
                        have hsawImpP : s0.sawHigh = true →
                            sP.sawHigh = true := by
                          intro hs
                          rw [hsawPs]
                          exact hs
                        have hcell0 : CellIs s0.snk.base.refs.inv key
                            (.str ps) := ⟨c, hlookKey, hobj⟩
                        have hcell1 : CellIs s1.snk.base.refs.inv key
                            (.str ps) := by
                          rw [hrefs1]
                          exact hcell0
                        have hcellP : CellIs sP.snk.base.refs.inv key
                            (.str ps) :=
                          cellIs_of_heap_obj_pres hheapP hcell1
                        have hhiP : close + 1 ≤ sP.n := by
                          rw [hnPs]; exact hhi
                        rw [hstrEq]
                        exact sd_set_i_ok_value (S := S) (s := s0)
                          (t := sP) (cacheKeys := true) (close := close)
                          (p := p) (obj := key) (st := ps)
                          (cs := ps.codePoints)
                          hInvP hdocPs hnPs hrefPs hcoPs hsawImpP
                          (by intro hck; cases hck) hhiP hpval hpnext
                          hrootP hcellP rfl
            | none =>
                dsimp only
                have hspecial1 : ModelFused.hasSpecial s1.doc bodyStart close =
                    false := by
                  rw [hdoc10]
                  exact hspecial
                have hfind1 : ModelFused.findClose s1.doc s1.i =
                    some close := by
                  rw [hdoc10, hi10]
                  exact hfind
                have hbodyStart1 : bodyStart = s1.i + 1 := by
                  rw [hi10]
                  exact hbodyStart
                have hhi1 : close + 1 ≤ s1.n := by
                  rw [hn10]
                  exact hhi
                have hbodyEq1 : body = parserBodyBytes s1 bodyStart close := by
                  simpa [parserBodyBytes, hdoc10] using hbodyEq
                have hascii1 : high = false → ∀ k, bodyStart ≤ k → k < close →
                    (parserDocByte s1 k).toNat < 0x80 := by
                  intro hh k hk1 hk2
                  have h := hascii hh k hk1 hk2
                  simpa [parserDocByte, hdoc10] using h
                have hlookup1 : ParserCacheLookupHitAgree S effects s1 :=
                  ParserCacheLookupHitAgree.of_agreement hcacheHit hheap1 hk10
                have hcons := sd_parseStringPlainAfterFind_denotes
                  (effects := effects) (s1 := s1)
                  (cacheable := (decide (len ≤ keyCacheMaxKey) &&
                    parserCacheUsable s0))
                  (cacheKeys := true) (high := high) (close := close)
                  (bodyStart := bodyStart) (len := len) (body := body)
                  heff hinv1 hspecial1 hfind1 hbodyStart1 hhi1 hlenExact
                  hbodyEq1 hascii1 hlookup1
                exact sd_denotes_congr_base_true hdoc10 hn10 hi10 href10
                  hco10 hsaw10 hcons
      · rw [if_neg husable]
        exact sd_parseStringPlainAfterFind_denotes (effects := effects)
          (s1 := s0)
          (cacheable := (decide (len ≤ keyCacheMaxKey) &&
            parserCacheUsable s0))
          (cacheKeys := true) (high := high) (close := close)
          (bodyStart := bodyStart) (len := len) (body := body)
          heff hinv0 hspecial hfind hbodyStart hhi hlenExact hbodyEq
          hascii hlookup0

private theorem sd_decode_ascii_step {bs : Bytes} {q close i : Nat} {b : UInt8}
    {suffix : List Nat}
    (hlt : i < close) (hget : bs[i]? = some b)
    (hctrl : ¬ b < 0x20) (hbs : b ≠ 0x5C) (hasc : b < 0x80)
    (hrec : ModelFused.decodeEscapedFrom bs q close (i + 1)
      (close - (i + 1)) = .done suffix) :
    ModelFused.decodeEscapedFrom bs q close i (close - i) =
      .done (b.toNat :: suffix) := by
  have hfuel : close - i = (close - (i + 1)) + 1 := by omega
  rw [hfuel]
  unfold ModelFused.decodeEscapedFrom
  rw [if_neg (by omega : ¬ i ≥ close)]
  simp only [hget]
  rw [if_neg hctrl]
  rw [if_neg hbs]
  rw [if_pos hasc]
  simp only [ModelFused.Step.map, hrec]

private theorem sd_decode_utf8_step {bs : Bytes} {q close i cp k : Nat}
    {b : UInt8} {suffix : List Nat}
    (hlt : i < close) (hget : bs[i]? = some b)
    (hctrl : ¬ b < 0x20) (hbs : b ≠ 0x5C) (hlo80 : ¬ b < 0x80)
    (hstep : ModelFused.utf8Step bs i close = some (cp, k))
    (hrec : ModelFused.decodeEscapedFrom bs q close (i + k)
      (close - i - 1) = .done suffix) :
    ModelFused.decodeEscapedFrom bs q close i (close - i) =
      .done (cp :: suffix) := by
  have hfuel : close - i = (close - i - 1) + 1 := by omega
  rw [hfuel]
  unfold ModelFused.decodeEscapedFrom
  rw [if_neg (by omega : ¬ i ≥ close)]
  simp only [hget]
  rw [if_neg hctrl]
  rw [if_neg hbs]
  rw [if_neg hlo80]
  simp only [hstep]
  simp only [ModelFused.Step.map, hrec]

private theorem sd_decode_escape_step {bs : Bytes} {q close i : Nat} {b e : UInt8}
    {cp next : Nat} {suffix : List Nat}
    (hlt : i < close) (hget : bs[i]? = some b) (hb : b = 0x5C)
    (hgetE : bs[i + 1]? = some e)
    (hesc : ModelFused.escapeAt bs q i e = .done (cp, next))
    (hrec : ModelFused.decodeEscapedFrom bs q close next
      (close - i - 1) = .done suffix) :
    ModelFused.decodeEscapedFrom bs q close i (close - i) =
      .done (cp :: suffix) := by
  have hctrl : ¬ b < 0x20 := by rw [hb]; decide
  have hfuel : close - i = (close - i - 1) + 1 := by omega
  rw [hfuel]
  unfold ModelFused.decodeEscapedFrom
  rw [if_neg (by omega : ¬ i ≥ close)]
  simp only [hget]
  rw [if_neg hctrl]
  rw [if_pos hb]
  simp only [hgetE]
  rw [hesc]
  simp only [ModelFused.Step.map, hrec]

private theorem sd_findClose_pos_of_ne_quote {bs : Bytes} {i close : Nat} {b : UInt8}
    (hscan : ModelFused.findCloseFrom (bs.drop i).toList i = some close)
    (hget : bs[i]? = some b) (hq : b ≠ 0x22) : i < close := by
  have hle := ModelFused.findCloseFrom_ge (bs.drop i).toList i close hscan
  by_cases heq : i = close
  · subst heq
    have hqget := ModelFused.findCloseFrom_close_get hscan
    rw [hget] at hqget
    injection hqget with hEq
    exact absurd hEq hq
  · omega

private theorem sd_findClose_from_escape_back {bs : Bytes} {i close : Nat}
    {c : UInt8}
    (hget : bs[i]? = some c) (hc : c = 0x5C)
    (hscan : ModelFused.findCloseFrom (bs.drop (i + 2)).toList (i + 2) =
      some close) :
    ModelFused.findCloseFrom (bs.drop i).toList i = some close := by
  have hstep := findCloseFrom_drop_step_escape (bs := bs) (j := i) (c := c)
    hget hc
  rw [hstep]
  exact hscan

private theorem sd_findClose_from_ord_back {bs : Bytes} {i close : Nat}
    {b : UInt8}
    (hget : bs[i]? = some b) (hq : b ≠ 0x22) (hbs : b ≠ 0x5C)
    (hscan : ModelFused.findCloseFrom (bs.drop (i + 1)).toList (i + 1) =
      some close) :
    ModelFused.findCloseFrom (bs.drop i).toList i = some close := by
  have hstep := findCloseFrom_drop_step_ordinary (bs := bs) (j := i)
    (c := b) hget hq hbs
  rw [hstep]
  exact hscan

private theorem sd_fastEscapedAux_accepted {S : Singletons}
    {effects : ParserStringEffects S} {s : ParserState} {q : Nat}
    (heff : effects.Spec S) :
    ∀ (fuel : Nat) (i o maxchar : Nat) (codes : List Nat)
      (rawHigh : Bool) (t : ParserState),
      s.n = s.doc.size → ParserInv S s →
      fastEscapedAux effects q fuel s i o maxchar codes rawHigh =
        .accepted t →
      ∃ (close : Nat) (suffix : List Nat),
        t.i = close + 1 ∧
        ModelFused.findCloseFrom (s.doc.drop i).toList i = some close ∧
        ModelFused.decodeEscapedFrom s.doc q close i (close - i) =
          .done suffix ∧
        ModelFused.bodyNonchar s.doc i close = none ∧
        ((∃ (obj : ObjId) (st : PyStr),
            ParserRootSlot t.snk (some obj) ∧
            CellIs t.snk.base.refs.inv obj (.str st) ∧
            st.codePoints = codes ++ suffix) ∨
         (ParserRootSlot t.snk none ∧ ParserNullPlaceholder t.snk none)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro i o maxchar codes rawHigh t hdoc hinv h
      simp only [fastEscapedAux] at h
      cases h
  | succ fuel ih =>
      intro i o maxchar codes rawHigh t hdoc hinv h
      have hdocLen : s.doc.length = s.n := sd_doc_size_eq hdoc
      simp only [fastEscapedAux] at h
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge] at h
        cases h
      · simp only [if_neg hge] at h
        have hilt : i < s.n := by omega
        have hget : s.doc[i]? = some (parserDocByte s i) :=
          sd_parserDocByte_getElem? hdoc hilt
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc] at h
          have hgetQ : s.doc[i]? = some 0x22 := by
            rw [← hc]
            exact hget
          have hfc_i : ModelFused.findCloseFrom (s.doc.drop i).toList i =
              some i := by
            have hd : s.doc.drop i = 0x22 +: s.doc.drop (i + 1) :=
              ByteString.drop_eq_getElem_cons hgetQ
            rw [hd, ByteString.toList_cons]
            exact ModelFused.findCloseFrom_quote
          have hdec0 : ModelFused.decodeEscapedFrom s.doc q i i (i - i) =
              .done [] := by
            simpa using ModelFused.decodeEscapedFrom_ge
              (bs := s.doc) (q := q) (close := i) (i := i)
              (fuel := i - i) (Nat.le_refl i)
          have hbn0 : ModelFused.bodyNonchar s.doc i i = none :=
            ModelFused.bodyNonchar_empty (Nat.le_refl i)
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc] at h
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb] at h
                      cases h
                  | ok u =>
                      cases u
                      simp only [hpb] at h
                      cases h
                      have hsh := sd_pushBuilt_error_ok (effects := effects)
                        heff (s := s) (s' := s2) (f := f) hinv hpb
                      rcases hsh with
                        ⟨_, _, _, _, _, _, _, _, hroot2, hpend2, _⟩
                      refine ⟨i, [], rfl, hfc_i, hdec0, hbn0, Or.inr ?_⟩
                      constructor
                      · show ParserRootSlot s2.snk none
                        exact hroot2
                      · show ParserNullPlaceholder s2.snk none
                        exact ⟨rfl, hpend2⟩
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc] at h
              obtain ⟨st, hcell, hcp, hinv1, _hdoc1, _hn1, _hi1,
                _href1, _hsaw1, _hk1, _hco1, _hfr1⟩ :=
                sd_newUnicodeFromCodes_ok_full (effects := effects) heff
                  (s := s) (s' := s1) (codes := codes) (nchars := o)
                  (maxchar := maxchar) (o := obj) hinv hnc
              obtain ⟨_, _, hpre, _⟩ :=
                newUnicodeFromCodes_ok_facts (effects := effects) heff
                  (s := s) (s' := s1) (codes := codes) (nchars := o)
                  (maxchar := maxchar) (o := obj) hinv hnc
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      simp only [hpb] at h
                      cases h
                  | ok u =>
                      cases u
                      simp only [hpb] at h
                      cases h
                      have hsh := sd_pushBuilt_ok_ok heff hinv1 hpre hpb
                      rcases hsh with
                        ⟨_, _, _, _, _, _, _, _, _, hroot2, hinvEq2, _⟩
                      refine ⟨i, [], rfl, hfc_i, hdec0, hbn0,
                        Or.inl ⟨obj, st, ?_, ?_, ?_⟩⟩
                      · show ParserRootSlot s2.snk (some obj)
                        exact hroot2
                      · show CellIs s2.snk.base.refs.inv obj (.str st)
                        rw [hinvEq2]
                        exact hcell
                      · show st.codePoints = codes ++ []
                        simpa using hcp
        · simp only [if_neg hc] at h
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl] at h
            cases h
          · simp only [if_neg hctrl] at h
            by_cases hbs : parserDocByte s i = 0x5C
            · simp only [if_neg (c := parserDocByte s i ≠ 0x5C)
                (by intro hne; exact hne hbs)] at h
              have hget0 : s.doc[i]? = some 0x5C := by
                rw [← hbs]
                exact hget
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1] at h
                cases h
              · simp only [if_neg hi1] at h
                have hi1lt : i + 1 < s.n := by omega
                have hget1 : s.doc[i + 1]? =
                    some (parserDocByte s (i + 1)) :=
                  sd_parserDocByte_getElem? hdoc hi1lt
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue] at h
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4] at h
                    cases h
                  · simp only [if_neg h4] at h
                    have hvalidHi : i + 1 + 4 < s.n := by omega
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx] at h
                        cases h
                    | some hi =>
                        simp only [hhx] at h
                        try dsimp only at h
                        have hhxAt : parserHex4At s (i + 2) = some hi := by
                          have hh := hhx
                          rw [show i + 1 + 1 = i + 2 by omega] at hh
                          exact hh
                        have hHexEq := sd_parserHex4At_eq_Hex4 (s := s)
                          (idx := i + 2) hdoc
                          (by omega : i + 2 + 3 < s.n)
                        have hHiHex : Hex4 (parserDocByte s (i + 2))
                            (parserDocByte s (i + 3))
                            (parserDocByte s (i + 4))
                            (parserDocByte s (i + 5)) = some hi := by
                          rw [hHexEq] at hhxAt
                          exact hhxAt
                        obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩,
                          ⟨v3, hv3⟩⟩ := hex4_vals hHiHex
                        have hval0 := hexVal_ne hv0
                        have hval1 := hexVal_ne hv1
                        have hval2 := hexVal_ne hv2
                        have hval3 := hexVal_ne hv3
                        have hget2 : s.doc[i + 2]? =
                            some (parserDocByte s (i + 2)) :=
                          sd_parserDocByte_getElem? hdoc (by omega)
                        have hget3 : s.doc[i + 3]? =
                            some (parserDocByte s (i + 3)) :=
                          sd_parserDocByte_getElem? hdoc (by omega)
                        have hget4 : s.doc[i + 4]? =
                            some (parserDocByte s (i + 4)) :=
                          sd_parserDocByte_getElem? hdoc (by omega)
                        have hget5 : s.doc[i + 5]? =
                            some (parserDocByte s (i + 5)) :=
                          sd_parserDocByte_getElem? hdoc (by omega)
                        have hhiResult : sd_hiResult s q i (i + 1) =
                            .ok hi := by
                          unfold sd_hiResult
                          rw [if_pos (by omega : (i + 1) + 4 < s.n)]
                          have hidx : (i + 1) + 1 = i + 2 := by omega
                          rw [hidx, hhxAt]
                        by_cases hsur : 0xD800 ≤ hi ∧ hi ≤ 0xDFFF
                        · simp only [if_pos hsur] at h
                          by_cases hdc : 0xDC00 ≤ hi
                          · simp only [if_pos hdc] at h
                            cases h
                          · simp only [if_neg hdc] at h
                            by_cases hge2n : (i + 1 + 5) + 1 ≥ s.n
                            · simp only [if_pos hge2n] at h
                              cases h
                            · simp only [if_neg hge2n] at h
                              by_cases hdocCond :
                                  (parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                    parserDocByte s ((i + 1 + 5) + 1) ≠
                                      0x75)
                              · simp only [if_pos hdocCond] at h
                                cases h
                              · simp only [if_neg hdocCond] at h
                                have hd1 : parserDocByte s (i + 1 + 5) =
                                    0x5C := by
                                  by_cases h : parserDocByte s (i + 1 + 5) =
                                      0x5C
                                  · exact h
                                  · exact absurd (Or.inl h) hdocCond
                                have hd2 : parserDocByte s ((i + 1 + 5) + 1) =
                                    0x75 := by
                                  by_cases h : parserDocByte s ((i + 1 + 5) + 1) =
                                      0x75
                                  · exact h
                                  · exact absurd (Or.inr h) hdocCond
                                by_cases hge3n : (i + 1 + 5) + 5 ≥ s.n
                                · simp only [if_pos hge3n] at h
                                  cases h
                                · simp only [if_neg hge3n] at h
                                  cases hlo : parserHex4At
                                      s ((i + 1 + 5) + 2) with
                                  | none =>
                                      simp only [hlo] at h
                                      try dsimp only at h
                                      cases h
                                  | some lo =>
                                      simp only [hlo] at h
                                      try dsimp only at h
                                      by_cases hlobad :
                                          lo < 0xDC00 ∨ lo > 0xDFFF
                                      · simp only [if_pos hlobad] at h
                                        try dsimp only at h
                                        cases h
                                      · simp only [if_neg hlobad] at h
                                        try dsimp only at h
                                        have hidx6 : i + 1 + 5 = i + 6 :=
                                          by omega
                                        have hidx7 : (i + 1 + 5) + 1 =
                                            i + 7 := by omega
                                        have hidx8 : (i + 1 + 5) + 2 =
                                            i + 8 := by omega
                                        have hd1' : parserDocByte s (i + 6) =
                                            0x5C := by
                                          rw [← hidx6]; exact hd1
                                        have hd2' : parserDocByte s (i + 7) =
                                            0x75 := by
                                          rw [← hidx7]; exact hd2
                                        have hlo' : parserHex4At s (i + 8) =
                                            some lo := by
                                          rw [← hidx8]; exact hlo
                                        have hloHexEq :=
                                          sd_parserHex4At_eq_Hex4 (s := s)
                                            (idx := i + 8) hdoc (by omega)
                                        have hLoHex : Hex4
                                            (parserDocByte s (i + 8))
                                            (parserDocByte s (i + 9))
                                            (parserDocByte s (i + 10))
                                            (parserDocByte s (i + 11)) =
                                            some lo := by
                                          rw [hloHexEq] at hlo'
                                          exact hlo'
                                        obtain ⟨⟨w0, hw0⟩, ⟨w1, hw1⟩,
                                          ⟨w2, hw2⟩, ⟨w3, hw3⟩⟩ :=
                                          hex4_vals hLoHex
                                        have hloq0 := hexVal_ne hw0
                                        have hloq1 := hexVal_ne hw1
                                        have hloq2 := hexVal_ne hw2
                                        have hloq3 := hexVal_ne hw3
                                        have hget6 : s.doc[i + 6]? =
                                            some 0x5C := by
                                          have hg := sd_parserDocByte_getElem?
                                            (s := s) (i := i + 6) hdoc (by omega)
                                          rw [hd1'] at hg
                                          exact hg
                                        have hget7 : s.doc[i + 7]? =
                                            some 0x75 := by
                                          have hg := sd_parserDocByte_getElem?
                                            (s := s) (i := i + 7) hdoc (by omega)
                                          rw [hd2'] at hg
                                          exact hg
                                        have hget8 : s.doc[i + 8]? =
                                            some (parserDocByte s (i + 8)) :=
                                          sd_parserDocByte_getElem? hdoc
                                            (by omega)
                                        have hget9 : s.doc[i + 9]? =
                                            some (parserDocByte s (i + 9)) :=
                                          sd_parserDocByte_getElem? hdoc
                                            (by omega)
                                        have hget10 : s.doc[i + 10]? =
                                            some (parserDocByte s (i + 10)) :=
                                          sd_parserDocByte_getElem? hdoc
                                            (by omega)
                                        have hget11 : s.doc[i + 11]? =
                                            some (parserDocByte s (i + 11)) :=
                                          sd_parserDocByte_getElem? hdoc
                                            (by omega)
                                        let cp : Nat := 0x10000 +
                                          ((hi - 0xD800) * 1024 +
                                            (lo - 0xDC00))
                                        let nxt : Nat := i + 12
                                        change (if IsNoncharacter cp = true then
                                            FastEscapedResult.declined s
                                          else if o ≥ 64 then
                                            FastEscapedResult.declined s
                                          else fastEscapedAux effects q fuel s nxt
                                            (o + 1)
                                            (if cp ≥ 0x80 ∧ cp > maxchar
                                              then cp else maxchar)
                                            (codes ++ [cp]) rawHigh) =
                                          .accepted t at h
                                        by_cases hncT :
                                            IsNoncharacter cp = true
                                        · simp only [if_pos hncT] at h
                                          cases h
                                        · simp only [if_neg hncT] at h
                                          by_cases ho : o ≥ 64
                                          · simp only [if_pos ho] at h
                                            cases h
                                          · simp only [if_neg ho] at h
                                            have hrec :
                                                fastEscapedAux effects q fuel s nxt
                                                  (o + 1)
                                                  (if cp ≥ 0x80 ∧ cp > maxchar
                                                    then cp else maxchar)
                                                  (codes ++ [cp]) rawHigh =
                                                  .accepted t := h
                                            obtain ⟨close, suffix, hti, hfc_next,
                                              hdec_next, hbn_next, hval⟩ :=
                                              ih nxt (o + 1)
                                                (if cp ≥ 0x80 ∧ cp > maxchar
                                                  then cp else maxchar)
                                                (codes ++ [cp]) rawHigh t hdoc hinv
                                                hrec
                                            have hncF : IsNoncharacter cp =
                                                false := by
                                              cases hh : IsNoncharacter cp with
                                              | false => rfl
                                              | true => exact absurd hh hncT
                                            have hhhigh : 0xD800 ≤ hi ∧
                                                hi ≤ 0xDBFF := by
                                              refine ⟨hsur.1, ?_⟩
                                              omega
                                            have hhlow : 0xDC00 ≤ lo ∧
                                                lo ≤ 0xDFFF := by
                                              refine ⟨?_, ?_⟩ <;> omega
                                            have hstepEsc :=
                                              findCloseFrom_drop_step_escape
                                                (bs := s.doc) (j := i)
                                                (c := parserDocByte s i) hget hbs
                                            have hord2 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 2)).toList
                                                    (i + 2) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 3)).toList
                                                    (i + 3) := by
                                              simpa [show (i + 2) + 1 = i + 3
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 2)
                                                  (c := parserDocByte s (i + 2))
                                                  hget2 hval0.1 hval0.2
                                            have hord3 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 3)).toList
                                                    (i + 3) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 4)).toList
                                                    (i + 4) := by
                                              simpa [show (i + 3) + 1 = i + 4
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 3)
                                                  (c := parserDocByte s (i + 3))
                                                  hget3 hval1.1 hval1.2
                                            have hord4 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 4)).toList
                                                    (i + 4) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 5)).toList
                                                    (i + 5) := by
                                              simpa [show (i + 4) + 1 = i + 5
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 4)
                                                  (c := parserDocByte s (i + 4))
                                                  hget4 hval2.1 hval2.2
                                            have hord5 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 5)).toList
                                                    (i + 5) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 6)).toList
                                                    (i + 6) := by
                                              simpa [show (i + 5) + 1 = i + 6
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 5)
                                                  (c := parserDocByte s (i + 5))
                                                  hget5 hval3.1 hval3.2
                                            have hstepEsc2 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 6)).toList
                                                    (i + 6) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 8)).toList
                                                    (i + 8) := by
                                              simpa [show (i + 6) + 2 = i + 8
                                                by omega] using
                                                findCloseFrom_drop_step_escape
                                                  (bs := s.doc) (j := i + 6)
                                                  (c := 0x5C) hget6 rfl
                                            have hord8 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 8)).toList
                                                    (i + 8) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 9)).toList
                                                    (i + 9) := by
                                              simpa [show (i + 8) + 1 = i + 9
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 8)
                                                  (c := parserDocByte s (i + 8))
                                                  hget8 hloq0.1 hloq0.2
                                            have hord9 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 9)).toList
                                                    (i + 9) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 10)).toList
                                                    (i + 10) := by
                                              simpa [show (i + 9) + 1 = i + 10
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 9)
                                                  (c := parserDocByte s (i + 9))
                                                  hget9 hloq1.1 hloq1.2
                                            have hord10 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 10)).toList
                                                    (i + 10) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 11)).toList
                                                    (i + 11) := by
                                              simpa [show (i + 10) + 1 = i + 11
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 10)
                                                  (c := parserDocByte s (i + 10))
                                                  hget10 hloq2.1 hloq2.2
                                            have hord11 :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 11)).toList
                                                    (i + 11) =
                                                  ModelFused.findCloseFrom
                                                    (s.doc.drop (i + 12)).toList
                                                    (i + 12) := by
                                              simpa [show (i + 11) + 1 = i + 12
                                                by omega] using
                                                findCloseFrom_drop_step_ordinary
                                                  (bs := s.doc) (j := i + 11)
                                                  (c := parserDocByte s (i + 11))
                                                  hget11 hloq3.1 hloq3.2
                                            have hfc_i :
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop i).toList i =
                                                  some close := by
                                              calc
                                                ModelFused.findCloseFrom
                                                    (s.doc.drop i).toList i
                                                  = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 2)).toList
                                                      (i + 2) := hstepEsc
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 3)).toList
                                                      (i + 3) := hord2
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 4)).toList
                                                      (i + 4) := hord3
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 5)).toList
                                                      (i + 5) := hord4
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 6)).toList
                                                      (i + 6) := hord5
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 8)).toList
                                                      (i + 8) := hstepEsc2
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 9)).toList
                                                      (i + 9) := hord8
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 10)).toList
                                                      (i + 10) := hord9
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 11)).toList
                                                      (i + 11) := hord10
                                                _ = ModelFused.findCloseFrom
                                                      (s.doc.drop (i + 12)).toList
                                                      (i + 12) := hord11
                                                _ = some close := by
                                                  simpa [nxt] using hfc_next
                                            have hlt_i : i < close :=
                                              sd_findClose_pos_of_ne_quote
                                                (bs := s.doc) (i := i)
                                                (close := close)
                                                (b := parserDocByte s i)
                                                hfc_i hget hc
                                            have hescDone :
                                                ModelFused.escapeAt s.doc q i
                                                    (parserDocByte s (i + 1)) =
                                                  .done (cp, i + 12) := by
                                              rw [hue]
                                              refine ModelFused.escapeAt_escPair_done
                                                (bs := s.doc) (q := q) (qpos := i)
                                                (h0 := parserDocByte s (i + 2))
                                                (h1 := parserDocByte s (i + 3))
                                                (h2 := parserDocByte s (i + 4))
                                                (h3 := parserDocByte s (i + 5))
                                                (l0 := parserDocByte s (i + 8))
                                                (l1 := parserDocByte s (i + 9))
                                                (l2 := parserDocByte s (i + 10))
                                                (l3 := parserDocByte s (i + 11))
                                                (hi := hi) (lo := lo) (c := cp)
                                                hget2 hget3 hget4 hget5 hget6 hget7
                                                hget8 hget9 hget10 hget11
                                                hHiHex hLoHex hhhigh hhlow ?_ hncF
                                              show cp = 0x10000 +
                                                (hi - 0xD800) * 0x400 +
                                                  (lo - 0xDC00)
                                              simp [cp]
                                              omega
                                            have hdec_next' :
                                                ModelFused.decodeEscapedFrom
                                                    s.doc q close nxt
                                                    (close - i - 1) =
                                                  .done suffix := by
                                              have hExtra :=
                                                sd_decodeEscapedFrom_extra s.doc
                                                  q close (close - nxt) nxt
                                                  (nxt - i - 1) rfl
                                              have hFuelEq :
                                                  close - nxt + (nxt - i - 1) =
                                                    close - i - 1 := by
                                                have hle : nxt ≤ close :=
                                                  ModelFused.findCloseFrom_ge
                                                    (s.doc.drop nxt).toList nxt
                                                    close hfc_next
                                                omega
                                              rw [hFuelEq] at hExtra
                                              rw [hExtra]
                                              exact hdec_next
                                            have hdec_i :
                                                ModelFused.decodeEscapedFrom
                                                    s.doc q close i (close - i) =
                                                  .done (cp :: suffix) :=
                                              sd_decode_escape_step
                                                (bs := s.doc) (q := q)
                                                (close := close) (i := i)
                                                (b := parserDocByte s i)
                                                (e := parserDocByte s (i + 1))
                                                (cp := cp) (next := nxt)
                                                (suffix := suffix)
                                                hlt_i hget hbs hget1 hescDone
                                                hdec_next'
                                            have hget1u : s.doc[i + 1]? =
                                                some 0x75 := by
                                              have hh := hget1
                                              rw [hue] at hh
                                              exact hh
                                            have hnxtle : i + 12 ≤ close := by
                                              have hle :=
                                                ModelFused.findCloseFrom_ge
                                                  (s.doc.drop nxt).toList nxt
                                                  close hfc_next
                                              simpa [nxt] using hle
                                            have hbn_i :
                                                ModelFused.bodyNonchar s.doc i
                                                    close = none :=
                                              (ModelFused.bodyNonchar_esc12
                                                (bs := s.doc) (i := i)
                                                (close := close)
                                                (h0 := parserDocByte s (i + 2))
                                                (h1 := parserDocByte s (i + 3))
                                                (h2 := parserDocByte s (i + 4))
                                                (h3 := parserDocByte s (i + 5))
                                                (l0 := parserDocByte s (i + 8))
                                                (l1 := parserDocByte s (i + 9))
                                                (l2 := parserDocByte s (i + 10))
                                                (l3 := parserDocByte s (i + 11))
                                                (hi := hi) (lo := lo)
                                                hget0 hget1u hget2 hget3 hget4
                                                hget5 hget6 hget7 hget8 hget9
                                                hget10 hget11 hHiHex hLoHex
                                                hnxtle).2 hbn_next
                                            refine ⟨close, cp :: suffix, hti,
                                              hfc_i, hdec_i, hbn_i, ?_⟩
                                            rcases hval with
                                              ⟨obj, st, hroot, hcell, hcp⟩ | hph
                                            · refine Or.inl
                                                ⟨obj, st, hroot, hcell, ?_⟩
                                              rw [hcp]
                                              exact List.append_assoc codes
                                                [cp] suffix
                                            · exact Or.inr hph
                        · simp only [if_neg hsur] at h
                          try dsimp only at h
                          by_cases hncT : IsNoncharacter hi = true
                          · simp only [if_pos hncT] at h
                            cases h
                          · simp only [if_neg hncT] at h
                            by_cases ho : o ≥ 64
                            · simp only [if_pos ho] at h
                              cases h
                            · simp only [if_neg ho] at h
                              let nxt : Nat := i + 6
                              change fastEscapedAux effects q fuel s nxt (o + 1)
                                  (if hi ≥ 0x80 ∧ hi > maxchar then hi
                                    else maxchar)
                                  (codes ++ [hi]) rawHigh = .accepted t at h
                              have hrec :
                                  fastEscapedAux effects q fuel s nxt (o + 1)
                                    (if hi ≥ 0x80 ∧ hi > maxchar then hi
                                      else maxchar)
                                    (codes ++ [hi]) rawHigh = .accepted t := h
                              obtain ⟨close, suffix, hti, hfc_next,
                                hdec_next, hbn_next, hval⟩ :=
                                ih nxt (o + 1)
                                  (if hi ≥ 0x80 ∧ hi > maxchar then hi
                                    else maxchar)
                                  (codes ++ [hi]) rawHigh t hdoc hinv hrec
                              have hncF : IsNoncharacter hi = false := by
                                cases hh : IsNoncharacter hi with
                                | false => rfl
                                | true => exact absurd hh hncT
                              have hstepEsc :=
                                findCloseFrom_drop_step_escape
                                  (bs := s.doc) (j := i)
                                  (c := parserDocByte s i) hget hbs
                              have hord2 :
                                  ModelFused.findCloseFrom
                                      (s.doc.drop (i + 2)).toList (i + 2) =
                                    ModelFused.findCloseFrom
                                      (s.doc.drop (i + 3)).toList (i + 3) := by
                                simpa [show (i + 2) + 1 = i + 3 by omega] using
                                  findCloseFrom_drop_step_ordinary
                                    (bs := s.doc) (j := i + 2)
                                    (c := parserDocByte s (i + 2))
                                    hget2 hval0.1 hval0.2
                              have hord3 :
                                  ModelFused.findCloseFrom
                                      (s.doc.drop (i + 3)).toList (i + 3) =
                                    ModelFused.findCloseFrom
                                      (s.doc.drop (i + 4)).toList (i + 4) := by
                                simpa [show (i + 3) + 1 = i + 4 by omega] using
                                  findCloseFrom_drop_step_ordinary
                                    (bs := s.doc) (j := i + 3)
                                    (c := parserDocByte s (i + 3))
                                    hget3 hval1.1 hval1.2
                              have hord4 :
                                  ModelFused.findCloseFrom
                                      (s.doc.drop (i + 4)).toList (i + 4) =
                                    ModelFused.findCloseFrom
                                      (s.doc.drop (i + 5)).toList (i + 5) := by
                                simpa [show (i + 4) + 1 = i + 5 by omega] using
                                  findCloseFrom_drop_step_ordinary
                                    (bs := s.doc) (j := i + 4)
                                    (c := parserDocByte s (i + 4))
                                    hget4 hval2.1 hval2.2
                              have hord5 :
                                  ModelFused.findCloseFrom
                                      (s.doc.drop (i + 5)).toList (i + 5) =
                                    ModelFused.findCloseFrom
                                      (s.doc.drop (i + 6)).toList (i + 6) := by
                                simpa [show (i + 5) + 1 = i + 6 by omega] using
                                  findCloseFrom_drop_step_ordinary
                                    (bs := s.doc) (j := i + 5)
                                    (c := parserDocByte s (i + 5))
                                    hget5 hval3.1 hval3.2
                              have hfc_i :
                                  ModelFused.findCloseFrom
                                      (s.doc.drop i).toList i = some close := by
                                calc
                                  ModelFused.findCloseFrom
                                      (s.doc.drop i).toList i
                                    = ModelFused.findCloseFrom
                                        (s.doc.drop (i + 2)).toList (i + 2) :=
                                      hstepEsc
                                  _ = ModelFused.findCloseFrom
                                        (s.doc.drop (i + 3)).toList (i + 3) :=
                                      hord2
                                  _ = ModelFused.findCloseFrom
                                        (s.doc.drop (i + 4)).toList (i + 4) :=
                                      hord3
                                  _ = ModelFused.findCloseFrom
                                        (s.doc.drop (i + 5)).toList (i + 5) :=
                                      hord4
                                  _ = ModelFused.findCloseFrom
                                        (s.doc.drop (i + 6)).toList (i + 6) :=
                                      hord5
                                  _ = some close := by
                                    simpa [nxt] using hfc_next
                              have hlt_i : i < close :=
                                sd_findClose_pos_of_ne_quote (bs := s.doc)
                                  (i := i) (close := close)
                                  (b := parserDocByte s i) hfc_i hget hc
                              have hescDone :
                                  ModelFused.escapeAt s.doc q i
                                      (parserDocByte s (i + 1)) =
                                    .done (hi, i + 6) := by
                                rw [hue]
                                exact ModelFused.escapeAt_escU_done (bs := s.doc)
                                  (q := q) (qpos := i)
                                  (h0 := parserDocByte s (i + 2))
                                  (h1 := parserDocByte s (i + 3))
                                  (h2 := parserDocByte s (i + 4))
                                  (h3 := parserDocByte s (i + 5))
                                  hget2 hget3 hget4 hget5 hHiHex hsur hncF
                              have hdec_next' :
                                  ModelFused.decodeEscapedFrom s.doc q close nxt
                                      (close - i - 1) = .done suffix := by
                                have hExtra :=
                                  sd_decodeEscapedFrom_extra s.doc q close
                                    (close - nxt) nxt (nxt - i - 1) rfl
                                have hFuelEq :
                                    close - nxt + (nxt - i - 1) =
                                      close - i - 1 := by
                                  have hle : nxt ≤ close :=
                                    ModelFused.findCloseFrom_ge
                                      (s.doc.drop nxt).toList nxt close hfc_next
                                  omega
                                rw [hFuelEq] at hExtra
                                rw [hExtra]
                                exact hdec_next
                              have hdec_i :
                                  ModelFused.decodeEscapedFrom s.doc q close i
                                      (close - i) = .done (hi :: suffix) :=
                                sd_decode_escape_step (bs := s.doc) (q := q)
                                  (close := close) (i := i)
                                  (b := parserDocByte s i)
                                  (e := parserDocByte s (i + 1))
                                  (cp := hi) (next := nxt) (suffix := suffix)
                                  hlt_i hget hbs hget1 hescDone hdec_next'
                              have hget1u : s.doc[i + 1]? = some 0x75 := by
                                have hh := hget1
                                rw [hue] at hh
                                exact hh
                              have he_lt : (parserDocByte s (i + 1)).toNat <
                                  0xED := by
                                rw [hue]
                                decide
                              have hnxtle : i + 6 ≤ close := by
                                have hle := ModelFused.findCloseFrom_ge
                                  (s.doc.drop nxt).toList nxt close hfc_next
                                simpa [nxt] using hle
                              have hbn_i :
                                  ModelFused.bodyNonchar s.doc i close = none :=
                                (ModelFused.bodyNonchar_esc6 (bs := s.doc)
                                  (i := i) (close := close)
                                  (h0 := parserDocByte s (i + 2))
                                  (h1 := parserDocByte s (i + 3))
                                  (h2 := parserDocByte s (i + 4))
                                  (h3 := parserDocByte s (i + 5))
                                  hget0 hget1u hget2 hget3 hget4 hget5
                                  hHiHex hnxtle).2 hbn_next
                              refine ⟨close, hi :: suffix, hti, hfc_i,
                                hdec_i, hbn_i, ?_⟩
                              rcases hval with
                                ⟨obj, st, hroot, hcell, hcp⟩ | hph
                              · refine Or.inl ⟨obj, st, hroot, hcell, ?_⟩
                                rw [hcp]
                                exact List.append_assoc codes [hi] suffix
                              · exact Or.inr hph
                · simp only [if_neg hue] at h
                  try dsimp only at h
                  generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt at h
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val] at h
                      try dsimp only at h
                      cases h
                  | some cp =>
                      simp only [hcp_val] at h
                      try dsimp only at h
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho] at h
                        cases h
                      · simp only [if_neg ho] at h
                        let nxt : Nat := i + 2
                        change fastEscapedAux effects q fuel s nxt (o + 1)
                            (if cp ≥ 0x80 ∧ cp > maxchar then cp
                              else maxchar)
                            (codes ++ [cp]) rawHigh = .accepted t at h
                        have hrec :
                            fastEscapedAux effects q fuel s nxt (o + 1)
                              (if cp ≥ 0x80 ∧ cp > maxchar then cp
                                else maxchar)
                              (codes ++ [cp]) rawHigh = .accepted t := h
                        obtain ⟨close, suffix, hti, hfc_next,
                          hdec_next, hbn_next, hval⟩ :=
                          ih nxt (o + 1)
                            (if cp ≥ 0x80 ∧ cp > maxchar then cp
                              else maxchar)
                            (codes ++ [cp]) rawHigh t hdoc hinv hrec
                        have hcpEq :
                            (if parserDocByte s (i + 1) = 0x22 then some 0x22
                             else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                             else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                             else if parserDocByte s (i + 1) = 0x62 then some 0x08
                             else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                             else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                             else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                             else if parserDocByte s (i + 1) = 0x74 then some 0x09
                             else none) = some cp :=
                          hcp_def.trans hcp_val
                        have hesc : EscVal (parserDocByte s (i + 1)) =
                            some cp := by
                          rw [← sd_parserEscCp?_eq_EscVal
                            (parserDocByte s (i + 1))]
                          exact hcpEq
                        have hescDone :
                            ModelFused.escapeAt s.doc q i
                                (parserDocByte s (i + 1)) = .done (cp, i + 2) :=
                          ModelFused.escapeAt_short (bs := s.doc) (q := q)
                            (qpos := i) (e := parserDocByte s (i + 1))
                            (c := cp) hesc
                        have hfc_i :
                            ModelFused.findCloseFrom
                                (s.doc.drop i).toList i = some close :=
                          sd_findClose_from_escape_back (bs := s.doc)
                            (i := i) (close := close)
                            (c := parserDocByte s i) hget hbs
                            (by simpa [nxt] using hfc_next)
                        have hlt_i : i < close :=
                          sd_findClose_pos_of_ne_quote (bs := s.doc)
                            (i := i) (close := close)
                            (b := parserDocByte s i) hfc_i hget hc
                        have hdec_next' :
                            ModelFused.decodeEscapedFrom s.doc q close nxt
                                (close - i - 1) = .done suffix := by
                          have hExtra :=
                            sd_decodeEscapedFrom_extra s.doc q close
                              (close - nxt) nxt (nxt - i - 1) rfl
                          have hFuelEq :
                              close - nxt + (nxt - i - 1) = close - i - 1 := by
                            have hle : nxt ≤ close :=
                              ModelFused.findCloseFrom_ge
                                (s.doc.drop nxt).toList nxt close hfc_next
                            omega
                          rw [hFuelEq] at hExtra
                          rw [hExtra]
                          exact hdec_next
                        have hdec_i :
                            ModelFused.decodeEscapedFrom s.doc q close i
                                (close - i) = .done (cp :: suffix) :=
                          sd_decode_escape_step (bs := s.doc) (q := q)
                            (close := close) (i := i)
                            (b := parserDocByte s i)
                            (e := parserDocByte s (i + 1))
                            (cp := cp) (next := nxt) (suffix := suffix)
                            hlt_i hget hbs hget1 hescDone hdec_next'
                        have he_lt : (parserDocByte s (i + 1)).toNat <
                            0xED := by
                          have h := sd_toNat_lt80_of_lt (escVal_lt hesc)
                          omega
                        have hnxtle2 : i + 2 ≤ close := by
                          have hle := ModelFused.findCloseFrom_ge
                            (s.doc.drop nxt).toList nxt close hfc_next
                          simpa [nxt] using hle
                        have hget0 : s.doc[i]? = some 0x5C := by
                          rw [← hbs]
                          exact hget
                        have hbn_next2 :
                            ModelFused.bodyNonchar s.doc (i + 2) close =
                              none := by
                          simpa [nxt] using hbn_next
                        have hbn_i :
                            ModelFused.bodyNonchar s.doc i close = none :=
                          (ModelFused.bodyNonchar_esc2 (bs := s.doc)
                            (i := i) (close := close)
                            (e := parserDocByte s (i + 1))
                            hget0 hget1 he_lt hnxtle2).2 hbn_next2
                        refine ⟨close, cp :: suffix, hti, hfc_i, hdec_i,
                          hbn_i, ?_⟩
                        rcases hval with
                          ⟨obj, st, hroot, hcell, hcp⟩ | hph
                        · refine Or.inl ⟨obj, st, hroot, hcell, ?_⟩
                          rw [hcp]
                          exact List.append_assoc codes [cp] suffix
                        · exact Or.inr hph
            · simp only [if_pos hbs] at h
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii] at h
                by_cases ho : o ≥ 64
                · simp only [if_pos ho] at h
                  cases h
                · simp only [if_neg ho] at h
                  have hrec :
                      fastEscapedAux effects q fuel s (i + 1) (o + 1) maxchar
                        (codes ++ [(parserDocByte s i).toNat]) rawHigh =
                        .accepted t := h
                  obtain ⟨close, suffix, hti, hfc_next, hdec_next, hbn_next,
                    hval⟩ :=
                    ih (i + 1) (o + 1) maxchar
                      (codes ++ [(parserDocByte s i).toNat]) rawHigh t hdoc hinv
                      hrec
                  have hfc_i :
                      ModelFused.findCloseFrom (s.doc.drop i).toList i =
                        some close :=
                    sd_findClose_from_ord_back (bs := s.doc) (i := i)
                      (close := close) (b := parserDocByte s i)
                      hget hc hbs hfc_next
                  have hlt_i : i < close :=
                    sd_findClose_pos_of_ne_quote (bs := s.doc) (i := i)
                      (close := close) (b := parserDocByte s i)
                      hfc_i hget hc
                  have hdec_i :
                      ModelFused.decodeEscapedFrom s.doc q close i (close - i) =
                        .done ((parserDocByte s i).toNat :: suffix) :=
                    sd_decode_ascii_step (bs := s.doc) (q := q)
                      (close := close) (i := i) (b := parserDocByte s i)
                      (suffix := suffix) hlt_i hget hctrl hbs hascii hdec_next
                  have hlt1 : (parserDocByte s i).toNat < 0xED := by
                    have h := UInt8.lt_iff_toNat_lt.mp hascii
                    have h128 : (0x80 : UInt8).toNat = 128 := by decide
                    omega
                  have hbn_i :
                      ModelFused.bodyNonchar s.doc i close = none :=
                    (ModelFused.bodyNonchar_byte (bs := s.doc) (i := i)
                      (close := close) (b0 := parserDocByte s i)
                      hget hlt1 (by omega)).2 hbn_next
                  refine ⟨close, (parserDocByte s i).toNat :: suffix,
                    hti, hfc_i, hdec_i, hbn_i, ?_⟩
                  rcases hval with
                    ⟨obj, st, hroot, hcell, hcp⟩ | hph
                  · refine Or.inl ⟨obj, st, hroot, hcell, ?_⟩
                    rw [hcp]
                    exact List.append_assoc codes
                      [(parserDocByte s i).toNat] suffix
                  · exact Or.inr hph
              · simp only [if_neg hascii] at h
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu] at h
                    cases h
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu] at h
                    by_cases hncT : IsNoncharacter cp = true
                    · simp only [if_pos hncT] at h
                      cases h
                    · simp only [if_neg hncT] at h
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho] at h
                        cases h
                      · simp only [if_neg ho] at h
                        have hrec :
                            fastEscapedAux effects q fuel s (i + k) (o + 1)
                              (Nat.max maxchar cp) (codes ++ [cp]) true =
                              .accepted t := h
                        obtain ⟨close, suffix, hti, hfc_next,
                          hdec_next, hbn_next, hval⟩ :=
                          ih (i + k) (o + 1) (Nat.max maxchar cp)
                            (codes ++ [cp]) true t hdoc hinv hrec
                        have hik_le : i + k ≤ close :=
                          ModelFused.findCloseFrom_ge
                            (s.doc.drop (i + k)).toList (i + k) close hfc_next
                        obtain ⟨hstopN, _hk0, hchar0, _hlen⟩ :=
                          ModelFused.utf8Step_forward hu
                        have hlenDoc : i + k ≤ s.doc.length := by
                          rw [hdocLen]
                          exact hstopN
                        have hstepClose :
                            ModelFused.utf8Step s.doc i close = some (cp, k) :=
                          ModelFused.utf8Step_of_utf8Char hchar0 hik_le hlenDoc
                        have hge80 : (0x80 : UInt8) ≤ parserDocByte s i := by
                          rw [UInt8.le_iff_toNat_le]
                          have hnot : ¬ (parserDocByte s i).toNat < 0x80 := by
                            intro hlt
                            exact hascii (UInt8.lt_iff_toNat_lt.mpr hlt)
                          exact Nat.le_of_not_lt hnot
                        have hcp80 : 0x80 ≤ cp := by
                          apply ModelFused.utf8Char_cp_ge80 hchar0
                          intro b0 hb0
                          have hd := ByteString.drop_eq_getElem_cons hget
                          rw [hd, ByteString.toList_cons] at hb0
                          simp at hb0
                          rw [← hb0]
                          exact hge80
                        have hqcp : cp ≠ 0x22 := by
                          intro hEq
                          rw [hEq] at hcp80
                          omega
                        have hcpbs : cp ≠ 0x5C := by
                          intro hEq
                          rw [hEq] at hcp80
                          omega
                        have hlenDrop :
                            (s.doc.drop i).length -
                              (s.doc.drop (i + k)).length = k := by
                          rw [ByteString.length_drop, ByteString.length_drop]
                          omega
                        have hfc_i :
                            ModelFused.findCloseFrom
                                (s.doc.drop i).toList i = some close := by
                          have hEq := ModelFused.findCloseFrom_utf8Char
                            hchar0 i hqcp hcpbs
                          rw [show (s.doc.drop i).drop k =
                              s.doc.drop (i + k) from
                            ByteString.drop_drop (bs := s.doc) (i := k)
                              (j := i)] at hEq
                          rw [hlenDrop] at hEq
                          exact hEq.trans hfc_next
                        have hlt_i : i < close :=
                          sd_findClose_pos_of_ne_quote (bs := s.doc)
                            (i := i) (close := close)
                            (b := parserDocByte s i) hfc_i hget hc
                        have hncF : IsNoncharacter cp = false := by
                          cases hh : IsNoncharacter cp with
                          | false => rfl
                          | true => exact absurd hh hncT
                        have hbn_i :
                            ModelFused.bodyNonchar s.doc i close = none :=
                          (ModelFused.bodyNonchar_utf8_transfer
                            (bs := s.doc) (i := i) (close := close)
                            (c := cp) (k := k) hstepClose hncF).2 hbn_next
                        have hdec_next' :
                            ModelFused.decodeEscapedFrom s.doc q close (i + k)
                                (close - i - 1) = .done suffix := by
                          have hExtra :=
                            sd_decodeEscapedFrom_extra s.doc q close
                              (close - (i + k)) (i + k) (i + k - i - 1) rfl
                          have hFuelEq :
                              close - (i + k) + (i + k - i - 1) =
                                close - i - 1 := by omega
                          rw [hFuelEq] at hExtra
                          rw [hExtra]
                          exact hdec_next
                        have hdec_i :
                            ModelFused.decodeEscapedFrom s.doc q close i
                                (close - i) = .done (cp :: suffix) :=
                          sd_decode_utf8_step (bs := s.doc) (q := q)
                            (close := close) (i := i) (cp := cp) (k := k)
                            (b := parserDocByte s i) (suffix := suffix)
                            hlt_i hget hctrl hbs hascii hstepClose hdec_next'
                        refine ⟨close, cp :: suffix, hti, hfc_i, hdec_i,
                          hbn_i, ?_⟩
                        rcases hval with
                          ⟨obj, st, hroot, hcell, hcp⟩ | hph
                        · refine Or.inl ⟨obj, st, hroot, hcell, ?_⟩
                          rw [hcp]
                          exact List.append_assoc codes [cp] suffix
                        · exact Or.inr hph
private theorem sd_fastEscapedAux_failed_noMemory {S : Singletons}
    {effects : ParserStringEffects S} {s : ParserState} {q : Nat}
    (heff : effects.Spec S) :
    ∀ (fuel : Nat) (i o maxchar : Nat) (codes : List Nat)
      (rawHigh : Bool) (t : ParserState) (e : ScanError),
      ParserInv S s →
      fastEscapedAux effects q fuel s i o maxchar codes rawHigh =
        .failed t e →
      e = .noMemory := by
  intro fuel
  induction fuel with
  | zero =>
      intro i o maxchar codes rawHigh t e hinv h
      simp only [fastEscapedAux] at h
      cases h
  | succ fuel ih =>
      intro i o maxchar codes rawHigh t e hinv h
      simp only [fastEscapedAux] at h
      by_cases hge : i ≥ s.n
      · simp only [if_pos hge] at h
        cases h
      · simp only [if_neg hge] at h
        by_cases hc : parserDocByte s i = 0x22
        · simp only [if_pos hc] at h
          cases hnc : effects.newUnicodeFromCodes s codes o maxchar with
          | error f =>
              simp only [hnc] at h
              cases hpb : effects.pushBuilt s (.error f) with
              | mk s2 res =>
                  cases res with
                  | error f2 =>
                      simp only [hpb] at h
                      injection h with _ hEq
                      have hno := sd_pushBuilt_error_err heff hinv hpb
                      rcases hno with ⟨hf2, _⟩
                      rw [hf2] at hEq
                      exact hEq.symm
                  | ok u =>
                      simp only [hpb] at h
                      cases h
          | ok pair =>
              obtain ⟨s1, obj⟩ := pair
              simp only [hnc] at h
              cases hpb : effects.pushBuilt s1 (.ok obj) with
              | mk s2 res =>
                  cases res with
                  | error f =>
                      simp only [hpb] at h
                      injection h with _ hEq
                      obtain ⟨hInv1, _, _, _⟩ :=
                        newUnicodeFromCodes_ok_facts heff hinv hnc
                      obtain ⟨_, _, hpre, _⟩ :=
                        newUnicodeFromCodes_ok_facts heff hinv hnc
                      have hno := sd_pushBuilt_ok_err heff hInv1 hpre hpb
                      rcases hno with ⟨hf, _⟩
                      rw [hf] at hEq
                      exact hEq.symm
                  | ok u =>
                      cases u
                      simp only [hpb] at h
                      cases h
        · simp only [if_neg hc] at h
          by_cases hctrl : parserDocByte s i < 0x20
          · simp only [if_pos hctrl] at h
            cases h
          · simp only [if_neg hctrl] at h
            by_cases hbs : parserDocByte s i = 0x5C
            · simp only [if_neg (c := parserDocByte s i ≠ 0x5C)
                (by intro hne; exact hne hbs)] at h
              by_cases hi1 : i + 1 ≥ s.n
              · simp only [if_pos hi1] at h
                cases h
              · simp only [if_neg hi1] at h
                by_cases hue : parserDocByte s (i + 1) = 0x75
                · simp only [if_pos hue] at h
                  by_cases h4 : i + 1 + 4 ≥ s.n
                  · simp only [if_pos h4] at h
                    cases h
                  · simp only [if_neg h4] at h
                    cases hhx : parserHex4At s (i + 1 + 1) with
                    | none =>
                        simp only [hhx] at h
                        cases h
                    | some hi =>
                        simp only [hhx] at h
                        try dsimp only at h
                        by_cases hsur : 0xD800 ≤ hi ∧ hi ≤ 0xDFFF
                        · simp only [if_pos hsur] at h
                          by_cases hdc : 0xDC00 ≤ hi
                          · simp only [if_pos hdc] at h
                            cases h
                          · simp only [if_neg hdc] at h
                            by_cases hge2 : (i + 1 + 5) + 1 ≥ s.n
                            · simp only [if_pos hge2] at h
                              cases h
                            · simp only [if_neg hge2] at h
                              by_cases hcond :
                                  (parserDocByte s (i + 1 + 5) ≠ 0x5C ∨
                                    parserDocByte s ((i + 1 + 5) + 1) ≠ 0x75)
                              · simp only [if_pos hcond] at h
                                cases h
                              · simp only [if_neg hcond] at h
                                by_cases hge3 : (i + 1 + 5) + 5 ≥ s.n
                                · simp only [if_pos hge3] at h
                                  cases h
                                · simp only [if_neg hge3] at h
                                  cases hlo : parserHex4At s ((i + 1 + 5) + 2) with
                                  | none =>
                                      simp only [hlo] at h
                                      try dsimp only at h
                                      cases h
                                  | some lo =>
                                      simp only [hlo] at h
                                      try dsimp only at h
                                      by_cases hlobad : lo < 0xDC00 ∨ lo > 0xDFFF
                                      · simp only [if_pos hlobad] at h
                                        try dsimp only at h
                                        cases h
                                      · simp only [if_neg hlobad] at h
                                        try dsimp only at h
                                        by_cases hncT : IsNoncharacter
                                            (0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00))) = true
                                        · simp only [if_pos hncT] at h
                                          cases h
                                        · simp only [if_neg hncT] at h
                                          by_cases ho : o ≥ 64
                                          · simp only [if_pos ho] at h
                                            cases h
                                          · simp only [if_neg ho] at h
                                            exact ih (i + 1 + 5 + 6) (o + 1)
                                              (if 0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00)) ≥ 0x80 ∧
                                                  0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00)) > maxchar
                                                then 0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00))
                                                else maxchar)
                                              (codes ++ [0x10000 + ((hi - 0xD800) * 1024 + (lo - 0xDC00))])
                                              rawHigh t e hinv h
                        · simp only [if_neg hsur] at h
                          try dsimp only at h
                          by_cases hncT : IsNoncharacter hi = true
                          · simp only [if_pos hncT] at h
                            cases h
                          · simp only [if_neg hncT] at h
                            by_cases ho : o ≥ 64
                            · simp only [if_pos ho] at h
                              cases h
                            · simp only [if_neg ho] at h
                              exact ih (i + 1 + 5) (o + 1)
                                (if hi ≥ 0x80 ∧ hi > maxchar then hi else maxchar)
                                (codes ++ [hi]) rawHigh t e hinv h
                · simp only [if_neg hue] at h
                  try dsimp only at h
                  generalize hcp_def :
                    (if parserDocByte s (i + 1) = 0x22 then some 0x22
                     else if parserDocByte s (i + 1) = 0x5C then some 0x5C
                     else if parserDocByte s (i + 1) = 0x2F then some 0x2F
                     else if parserDocByte s (i + 1) = 0x62 then some 0x08
                     else if parserDocByte s (i + 1) = 0x66 then some 0x0C
                     else if parserDocByte s (i + 1) = 0x6E then some 0x0A
                     else if parserDocByte s (i + 1) = 0x72 then some 0x0D
                     else if parserDocByte s (i + 1) = 0x74 then some 0x09
                     else none) = cpOpt at h
                  cases hcp_val : cpOpt with
                  | none =>
                      simp only [hcp_val] at h
                      try dsimp only at h
                      cases h
                  | some cp =>
                      simp only [hcp_val] at h
                      try dsimp only at h
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho] at h
                        cases h
                      · simp only [if_neg ho] at h
                        exact ih (i + 2) (o + 1)
                          (if cp ≥ 0x80 ∧ cp > maxchar then cp else maxchar)
                          (codes ++ [cp]) rawHigh t e hinv h
            · simp only [if_pos hbs] at h
              by_cases hascii : parserDocByte s i < 0x80
              · simp only [if_pos hascii] at h
                by_cases ho : o ≥ 64
                · simp only [if_pos ho] at h
                  cases h
                · simp only [if_neg ho] at h
                  exact ih (i + 1) (o + 1) maxchar
                    (codes ++ [(parserDocByte s i).toNat]) rawHigh t e hinv h
              · simp only [if_neg hascii] at h
                cases hu : ModelFused.utf8Step s.doc i s.n with
                | none =>
                    simp only [hu] at h
                    cases h
                | some pk =>
                    obtain ⟨cp, k⟩ := pk
                    simp only [hu] at h
                    by_cases hncT : IsNoncharacter cp = true
                    · simp only [if_pos hncT] at h
                      cases h
                    · simp only [if_neg hncT] at h
                      by_cases ho : o ≥ 64
                      · simp only [if_pos ho] at h
                        cases h
                      · simp only [if_neg ho] at h
                        exact ih (i + k) (o + 1) (Nat.max maxchar cp)
                          (codes ++ [cp]) true t e hinv h
private theorem sd_findClose_none_ge {s : ParserState} {j : Nat}
    (hdoc : s.n = s.doc.size) (hj : j ≥ s.n) :
    ModelFused.findCloseFrom (s.doc.drop j).toList j = none := by
  have hlen : s.doc.length = s.n := sd_doc_size_eq hdoc
  have hdrop : s.doc.drop j = ByteString.empty := by
    apply ByteString.eq_of_toList_eq
    rw [ByteString.toList_drop, ByteString.toList_empty]
    exact List.drop_eq_nil_of_le (by rw [ByteString.toList_length]; omega)
  rw [hdrop, ByteString.toList_empty]
  rfl

private def ParserScanModel (S : Singletons) (effects : ParserStringEffects S)
    (s : ParserState) (q : Nat) : ParserStringScan → Prop
  | .done _ _ _ _ => True
  | .accepted t =>
      ∃ (cs : List Nat) (p : ModelFused.Parsed q),
        ModelFused.stringAt s.doc q = .done p ∧
        p.value = .string cs ∧ p.next = t.i ∧
        ((∃ (obj : ObjId) (st : PyStr),
            ParserRootSlot t.snk (some obj) ∧
            CellIs t.snk.base.refs.inv obj (.str st) ∧
            st.codePoints = cs) ∨
          (ParserRootSlot t.snk none ∧ ParserNullPlaceholder t.snk none))
  | .error t e =>
      e = .noMemory ∨
        (e = .refused ∧ ModelFused.findClose s.doc q = none ∧
          t = (parserFailSource s sinkReasonUnexpectedEnd q).1)

private theorem sd_fastScan_accepted_model {S : Singletons}
    {effects : ParserStringEffects S} {s : ParserState} {q : Nat}
    (heff : effects.Spec S) (hdoc : s.n = s.doc.size)
    (hinv : ParserInv S s) {j : Nat} {special high : Bool}
    (hinvScan : ScanInv s q j special high)
    (hj1 : q + 1 ≤ j) (hjlt : j < s.n)
    (hbs : parserDocByte s j = 0x5C)
    {t : ParserState}
    (hfast : fastEscapedSource effects s q = .accepted t) :
    ParserScanModel S effects s q (.accepted t) := by
  unfold ParserScanModel
  have hget0 := sd_parserDocByte_getElem? (s := s) (i := j) hdoc hjlt
  have hgetj : s.doc[j]? = some 0x5C := by
    rw [<- hbs]
    exact hget0
  have hfa : fastEscapedAux effects q (s.n + 1) s (q + 1) 0 0 [] false =
      .accepted t := by
    simpa [fastEscapedSource] using hfast
  obtain ⟨close, suffix, hti, hfcStart, hdecStart, hbnStart, hval⟩ :=
    sd_fastEscapedAux_accepted (S := S) (effects := effects) (s := s) (q := q)
      heff (s.n + 1) (q + 1) 0 0 [] false t hdoc hinv hfa
  have hfindQ : ModelFused.findClose s.doc q = some close := by
    simpa [ModelFused.findClose] using hfcStart
  have hfcj : ModelFused.findCloseFrom (s.doc.drop j).toList j = some close := by
    rw [<- hinvScan.1]
    exact hfindQ
  have hltJ : j < close :=
    sd_findClose_pos_of_ne_quote (bs := s.doc) (i := j) (close := close)
      (b := 0x5C) hfcj hgetj (by decide : (0x5C : UInt8) ≠ 0x22)
  have hspecial : ModelFused.hasSpecial s.doc (q + 1) close = true :=
    hasSpecial_eq_true_of_mem (bs := s.doc) (lo := q + 1) (hi := close) (j := j)
      hgetj hj1 hltJ (Or.inl rfl)
  have hdecEsc : ModelFused.decodeEscaped s.doc q (q + 1) close = .done suffix := by
    unfold ModelFused.decodeEscaped
    simp only [hdecStart, hbnStart]
  have hstr := sd_stringAt_escaped_done (bs := s.doc) (q := q) (close := close)
    (cs := suffix) hfindQ hspecial hdecEsc
  rcases hstr with ⟨p, hpstr, hpval, hpnext⟩
  refine ⟨suffix, p, hpstr, hpval, ?_, ?_⟩
  · rw [hti]
    exact hpnext
  · rcases hval with ⟨obj, st, hroot, hcell, hcp⟩ | hph
    · refine Or.inl ⟨obj, st, hroot, hcell, ?_⟩
      simpa using hcp
    · exact Or.inr hph

private theorem sd_tailScan_model {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (j : Nat) (special high : Bool),
      s.n = s.doc.size → ParserInv S s → q + 1 ≤ j →
      s.n < j + fuel → ScanInv s q j special high →
      ParserScanModel S effects s q
        (parserTailScan effects q fuel s j special high) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s j special high hdoc hinv hj hfuel hinvScan
      simp only [parserTailScan]
      unfold ParserScanModel
      right
      refine ⟨rfl, ?_, rfl⟩
      rw [hinvScan.1]
      exact sd_findClose_none_ge hdoc (by omega)
  | succ fuel ih =>
      intro s j special high hdoc hinv hj hfuel hinvScan
      simp only [parserTailScan]
      by_cases hge : j ≥ s.n
      · simp only [if_pos hge]
        unfold ParserScanModel
        right
        refine ⟨rfl, ?_, rfl⟩
        rw [hinvScan.1]
        exact sd_findClose_none_ge hdoc (by omega)
      · simp only [if_neg hge]
        have hjlt : j < s.n := by omega
        have hcval := sd_parserDocByte_getElem? (s := s) (i := j) hdoc hjlt
        by_cases hq : parserDocByte s j = 0x22
        · simp only [if_pos hq]
          unfold ParserScanModel
          exact trivial
        · simp only [if_neg hq]
          by_cases hbs : parserDocByte s j = 0x5C
          · simp only [if_pos hbs]
            cases hf : fastEscapedSource effects s q with
            | accepted t =>
                simp only [hf]
                exact sd_fastScan_accepted_model (effects := effects) heff hdoc hinv
                  hinvScan hj hjlt hbs hf
            | failed t e =>
                simp only [hf]
                unfold ParserScanModel
                left
                have hfa : fastEscapedAux effects q (s.n + 1) s (q + 1) 0 0 [] false =
                    .failed t e := by
                  simpa [fastEscapedSource] using hf
                exact sd_fastEscapedAux_failed_noMemory (S := S)
                  (effects := effects) (s := s) (q := q) heff
                  (s.n + 1) (q + 1) 0 0 [] false t e hinv hfa
            | declined u =>
                simp only [hf]
                have hstep : ModelFused.findClose s.doc q =
                    ModelFused.findCloseFrom (s.doc.drop (j + 2)).toList (j + 2) := by
                  rcases hinvScan with ⟨hfc, _, _, _⟩
                  rw [hfc, findCloseFrom_drop_step_escape hcval hbs]
                have hinv2 : ScanInv s q (j + 2) true high := by
                  refine ⟨hstep, ?_, ?_, ?_⟩
                  · intro h; cases h
                  · intro h; cases h
                  · intro _
                    rcases hinvScan with ⟨_, _, _, hspT⟩
                    cases hsp : special with
                    | true =>
                        rcases hspT hsp with ⟨k, hk1, hk2, hks⟩
                        exact ⟨k, hk1, by omega, hks⟩
                    | false =>
                        exact ⟨j, by omega, by omega, Or.inl hbs⟩
                exact ih s (j + 2) true high hdoc hinv (by omega)
                  (by omega) hinv2
          · simp only [if_neg hbs]
            let high' := high || decide (0x80 ≤ (parserDocByte s j).toNat)
            have hinv1 : ScanInv s q (j + 1)
                (special || decide (parserDocByte s j < 0x20)) high' := by
              rcases hinvScan with ⟨hfc, hspf, hhi, hspT⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [hfc, findCloseFrom_drop_step_ordinary hcval hq hbs]
              · intro hsp'
                have hsp0 : special = false := by
                  cases special with
                  | false => rfl
                  | true => simp at hsp'
                have hctl : ¬ parserDocByte s j < 0x20 := by
                  intro hlt
                  simp [hsp0, hlt] at hsp'
                intro k hk1 hk2
                by_cases hkj : k < j
                · exact hspf hsp0 k hk1 hkj
                · have hke : k = j := by omega
                  subst hke
                  exact parserSpecialByte_false_of hq hbs hctl
              · intro hsp' hhi'
                have hsp0 : special = false := by
                  cases special with
                  | false => rfl
                  | true => simp at hsp'
                have hhigh0 : high = false := by
                  have := hhi'
                  simp [high'] at this
                  exact this.1
                have hlt80 : (parserDocByte s j).toNat < 0x80 := by
                  have := hhi'
                  simp [high'] at this
                  exact this.2
                intro k hk1 hk2
                by_cases hkj : k < j
                · exact hhi hsp0 hhigh0 k hk1 hkj
                · have hke : k = j := by omega
                  subst hke
                  exact hlt80
              · intro hsp'
                have hcond : (special || decide (parserDocByte s j < 0x20)) = true := hsp'
                rcases Bool.or_eq_true_iff.mp hcond with hspT0 | hlt
                · cases special with
                  | true =>
                      rcases hspT rfl with ⟨k, hk1, hk2, hks⟩
                      exact ⟨k, hk1, by omega, hks⟩
                  | false => simp at hspT0
                · have hctrl : parserDocByte s j < 0x20 := by
                    simpa using hlt
                  exact ⟨j, by omega, by omega, Or.inr hctrl⟩
            exact ih s (j + 1)
              (special || decide (parserDocByte s j < 0x20)) high' hdoc hinv
              (by omega) (by omega) hinv1

private theorem sd_blockScan_model {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S) (q : Nat) :
    ∀ (fuel : Nat) (s : ParserState) (i : Nat) (special hvHigh : Bool),
      s.n = s.doc.size → ParserInv S s → q + 1 ≤ i → special = false →
      ScanInv s q i special hvHigh →
      ParserScanModel S effects s q
        (parserBlockScan effects q fuel s i special hvHigh) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i special hvHigh hdoc hinv hi hsp hinvScan
      simp only [parserBlockScan]
      exact sd_tailScan_model (effects := effects) heff q (s.n + 1) s i
        special hvHigh hdoc hinv hi (by omega) hinvScan
  | succ fuel ih =>
      intro s i special hvHigh hdoc hinv hi hsp hinvScan
      simp only [parserBlockScan]
      by_cases hfit : i + 32 ≤ s.n
      · simp only [if_pos hfit]
        let block := (List.range 32).map (fun k => parserDocByte s (i + k))
        let hvHigh' := hvHigh || block.any (fun b => decide (0x80 ≤ b.toNat))
        cases hfs : parserFirstSpecial? block with
        | none =>
            dsimp only
            have hmemBlock : ∀ t, t < 32 →
                parserDocByte s (i + t) ∈ block := by
              intro t ht
              exact block_mem s i t ht
            have hallBlock : ∀ t, t < 32 →
                parserSpecialByte (parserDocByte s (i + t)) = false :=
              fun t ht => parserFirstSpecial?_none_mem hfs _ (hmemBlock t ht)
            have hvHighFalse : hvHigh' = false → hvHigh = false ∧
                ∀ t, t < 32 → (parserDocByte s (i + t)).toNat < 0x80 := by
              intro hh
              have hor := hh
              simp only [hvHigh', Bool.or_eq_false_iff] at hor
              refine ⟨hor.1, ?_⟩
              intro t ht
              have hp := list_any_false_mem hor.2 (parserDocByte s (i + t))
                (hmemBlock t ht)
              simpa using hp
            have hinvNext : ScanInv s q (i + 32) special hvHigh' := by
              rcases hinvScan with ⟨hfc, hspf, hhi, hspT⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · have hsteps : ModelFused.findCloseFrom
                    (s.doc.drop i).toList i =
                    ModelFused.findCloseFrom (s.doc.drop (i + 32)).toList
                      (i + 32) := by
                  apply findCloseFrom_drop_ordinary_range (by omega)
                  intro j hj1 hj2
                  have hjlt : j < s.doc.length := by
                    rw [ByteString.length_eq_size, ← hdoc]
                    omega
                  have hget := sd_parserDocByte_getElem? (s := s) (i := j) hdoc
                    (by rw [hdoc]; exact hjlt)
                  refine ⟨parserDocByte s j, hget, ?_, ?_⟩
                  · have hspj := hallBlock (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).1
                  · have hspj := hallBlock (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).2.1
                rw [hfc, hsteps]
              · intro _ k hk1 hk2
                by_cases hki : k < i
                · exact hspf hsp k hk1 hki
                · have hspj := hallBlock (k - i) (by omega)
                  rw [show i + (k - i) = k by omega] at hspj
                  exact hspj
              · intro _ hh k hk1 hk2
                by_cases hki : k < i
                · exact hhi hsp (hvHighFalse hh).1 k hk1 hki
                · have hpt := (hvHighFalse hh).2 (k - i) (by omega)
                  rw [show i + (k - i) = k by omega] at hpt
                  exact hpt
              · intro htrue
                rw [hsp] at htrue
                cases htrue
            exact ih s (i + 32) special hvHigh' hdoc hinv (by omega) hsp hinvNext
        | some k =>
            dsimp only
            have hklt : k < block.length := parserFirstSpecial?_lt hfs
            have hk32 : k < 32 := by simpa [block] using hklt
            have hiat : i + k < s.n := by omega
            have hgeAt : q + 1 ≤ i + k := by omega
            have hmemBlock : ∀ t, t < 32 →
                parserDocByte s (i + t) ∈ block := by
              intro t ht
              exact block_mem s i t ht
            have hpref : ∀ t, t < k →
                parserSpecialByte (parserDocByte s (i + t)) = false := by
              intro t ht
              have hb := block_get s i t (by omega)
              have hb' : block[t]? = some (parserDocByte s (i + t)) := by
                simpa [block] using hb
              exact parserFirstSpecial?_prefix hfs t ht _ hb'
            obtain ⟨bk, hbk, hbspecial⟩ := parserFirstSpecial?_some_special hfs
            have hbkval : bk = parserDocByte s (i + k) := by
              have hb := block_get s i k hk32
              have hb' : block[k]? = some (parserDocByte s (i + k)) := by
                simpa [block] using hb
              rw [hb'] at hbk
              injection hbk with h
              exact h.symm
            subst bk
            have hinvAt : ScanInv s q (i + k) false hvHigh' := by
              rcases hinvScan with ⟨hfc, hspf, hhi, hspT⟩
              refine ⟨?_, ?_, ?_, ?_⟩
              · have hsteps : ModelFused.findCloseFrom
                    (s.doc.drop i).toList i =
                    ModelFused.findCloseFrom (s.doc.drop (i + k)).toList
                      (i + k) := by
                  apply findCloseFrom_drop_ordinary_range (by omega)
                  intro j hj1 hj2
                  have hjlt : j < s.doc.length := by
                    rw [ByteString.length_eq_size, ← hdoc]
                    omega
                  have hget := sd_parserDocByte_getElem? (s := s) (i := j) hdoc
                    (by rw [hdoc]; exact hjlt)
                  refine ⟨parserDocByte s j, hget, ?_, ?_⟩
                  · have hspj := hpref (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).1
                  · have hspj := hpref (j - i) (by omega)
                    rw [show i + (j - i) = j by omega] at hspj
                    exact (parserSpecialByte_false_iff hspj).2.1
                rw [hfc, hsteps]
              · intro _ kk hk1 hk2
                by_cases hki : kk < i
                · exact hspf hsp kk hk1 hki
                · have hspj := hpref (kk - i) (by omega)
                  rw [show i + (kk - i) = kk by omega] at hspj
                  exact hspj
              · intro _ hh kk hk1 hk2
                by_cases hki : kk < i
                · have hor := hh
                  simp only [hvHigh', Bool.or_eq_false_iff] at hor
                  exact hhi hsp hor.1 kk hk1 hki
                · have hor := hh
                  simp only [hvHigh', Bool.or_eq_false_iff] at hor
                  have hpt := (list_any_false_mem hor.2)
                    (parserDocByte s (i + (kk - i))) (hmemBlock (kk - i) (by omega))
                  rw [show i + (kk - i) = kk by omega] at hpt
                  simpa using hpt
              · intro htrue; cases htrue
            let atIdx := i + k
            let b := parserDocByte s atIdx
            have hbEq : b = parserDocByte s (i + k) := rfl
            by_cases hqat : parserDocByte s (i + k) = 0x22
            · simp only [if_pos hqat]
              unfold ParserScanModel
              exact trivial
            · simp only [if_neg hqat]
              by_cases hbsat : parserDocByte s (i + k) = 0x5C
              · simp only [if_pos hbsat]
                cases hf : fastEscapedSource effects s q with
                | accepted t =>
                    simp only [hf]
                    exact sd_fastScan_accepted_model (effects := effects) heff
                      hdoc hinv hinvAt hgeAt hiat hbsat hf
                | failed t e =>
                    simp only [hf]
                    unfold ParserScanModel
                    left
                    have hfa : fastEscapedAux effects q (s.n + 1) s (q + 1)
                        0 0 [] false = .failed t e := by
                      simpa [fastEscapedSource] using hf
                    exact sd_fastEscapedAux_failed_noMemory (S := S)
                      (effects := effects) (s := s) (q := q) heff
                      (s.n + 1) (q + 1) 0 0 [] false t e hinv hfa
                | declined u =>
                    simp only [hf]
                    cases hclose : ModelFused.findClose s.doc q with
                    | some close =>
                        simp only [hclose]
                        unfold ParserScanModel
                        exact trivial
                    | none =>
                        simp only [hclose]
                        unfold ParserScanModel
                        right
                        refine ⟨rfl, hclose, rfl⟩
              · simp only [if_neg hbsat]
                cases hclose : ModelFused.findClose s.doc q with
                | some close =>
                    simp only [hclose]
                    unfold ParserScanModel
                    exact trivial
                | none =>
                    simp only [hclose]
                    unfold ParserScanModel
                    right
                    refine ⟨rfl, hclose, rfl⟩
      · simp only [if_neg hfit]
        exact sd_tailScan_model (effects := effects) heff q (s.n + 1) s i
          special hvHigh hdoc hinv hi (by omega) hinvScan
private theorem sd_parseEscapedStagedSource_denotes {S : Singletons}
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} {q bodyStart close : Nat} {cacheKeys : Bool}
    (hinv : ParserInv S s)
    (hq : q = s.i) (hbodyStart : bodyStart = q + 1)
    (hfind : ModelFused.findClose s.doc q = some close)
    (hspecial : ModelFused.hasSpecial s.doc bodyStart close = true) :
    ParseStringOutcomeDenotes S s cacheKeys
      (parseEscapedStagedSource effects s q bodyStart close)
      (ModelFused.stringAt s.doc s.i) := by
  unfold parseEscapedStagedSource
  dsimp only
  split
  · exact sd_stagedRun_denotes (effects := effects) heff (s := s) (s0 := s)
      (q := q) (bodyStart := bodyStart) (close := close)
      (cacheKeys := cacheKeys) hinv hinv rfl rfl rfl rfl rfl rfl rfl
      hq hbodyStart hfind hspecial
      (stagedDecodeAux effects q bodyStart close (s.n + 1) s bodyStart
        0 0 false []) rfl
  · cases hcb : codeBufSource effects.A s.mem s.snk.base.scratch
        (close - bodyStart + 1) true (fun _ => 0) with
    | ok slot len scr' mem' =>
        simp only [hcb]
        let s1 : ParserState :=
          { s with mem := mem',
                   snk := { s.snk with base :=
                     { s.snk.base with scratch := scr' } } }
        have hcbInv := codeBufSource_parserInv (S := S) (A := effects.A)
          heff.alloc_admissible (s := s) hinv
          (need := close - bodyStart + 1) hcb
        dsimp only at hcbInv
        rcases hcbInv with ⟨hinv1, _hstk, _hrt, _hfrm⟩
        exact sd_stagedRun_denotes (effects := effects) heff (s := s) (s0 := s1)
          (q := q) (bodyStart := bodyStart) (close := close)
          (cacheKeys := cacheKeys) hinv hinv1 rfl rfl rfl rfl rfl rfl rfl
          hq hbodyStart hfind hspecial
          (stagedDecodeAux effects q bodyStart close (s.n + 1) s1 bodyStart
            0 0 false []) rfl
    | fail mem' =>
        simp only [hcb]
        have hmem : mem' = s.mem :=
          codeBufSource_fail_unchanged (A := effects.A) hcb
        subst mem'
        apply sd_denotes_noMemory (S := S) (s := s)
          (t := { s with mem := s.mem }) (cacheKeys := cacheKeys)
          (e := ScanError.ofFail .noMemory) rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · intro _
          rfl
        · exact hinv
    | alignmentFault =>
        simp only [hcb]
        apply sd_denotes_noMemory (S := S) (s := s) (t := s)
          (cacheKeys := cacheKeys) (e := ScanError.ofFail .noMemory) rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · intro _
          rfl
        · exact hinv
    | overflow =>
        simp only [hcb]
        apply sd_denotes_noMemory (S := S) (s := s) (t := s)
          (cacheKeys := cacheKeys) (e := ScanError.ofFail .noMemory) rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · intro _
          rfl
        · exact hinv
theorem parseStringSource_denotation {S : Singletons} {A : AllocOp}
    {E : Env}
    (hA : A.Admissible) (hL : E.layout.sequence.Assumptions)
    {effects : ParserStringEffects S} (heff : effects.Spec S)
    {s : ParserState} (hinv : ParserInv S s) (cacheKeys : Bool)
    (hcacheContent : ParserKeyCacheContent s)
    (hcacheHit : ParserCacheStringHitAgreement S effects s)
    (r : ScanOutcome ParserState)
    (h : parseStringSource effects s cacheKeys = r) :
    ParseStringCallSpec S s cacheKeys r ∧
      ParseStringOutcomeDenotes S s cacheKeys r
        (ModelFused.stringAt s.doc s.i) := by
  refine ⟨parseStringSource_contract hA hL heff hinv cacheKeys r h, ?_⟩
  have hden : ParseStringOutcomeDenotes S s cacheKeys
      (parseStringSource effects s cacheKeys)
      (ModelFused.stringAt s.doc s.i) := by
    unfold parseStringSource
    dsimp only
    have hscanModel : ParserScanModel S effects s s.i
        (parserStringScanSource effects s s.i) := by
      unfold parserStringScanSource
      exact sd_blockScan_model (effects := effects) heff s.i (s.n + 1) s
        (s.i + 1) false false hinv.docShape hinv (by omega) rfl
        (scanInv_init s s.i)
    cases hscan : parserStringScanSource effects s s.i with
    | accepted t =>
        dsimp only
        rw [hscan] at hscanModel
        unfold ParserScanModel at hscanModel
        rcases hscanModel with ⟨cs, p, hstr, hpval, hpnext, hval⟩
        have hcs := cs_parserStringScanSource (effects := effects) heff s s.i
          hinv rfl
        rw [hscan] at hcs
        unfold CsScanSpec at hcs
        rcases hcs with ⟨hinvT, hdocT, hnT, hcoT, hltI, hleN, hrefT,
          hsawT, hkcT⟩
        rw [hstr]
        rcases hval with ⟨obj, st, hroot, hcell, hcp⟩ | ⟨hroot, hph⟩
        · refine sd_denotes_ok (S := S) (s := s) (t := t)
            (cacheKeys := cacheKeys) (p := p) (cs := cs)
            hpval hpnext.symm ?_ hdocT hnT hrefT hcoT ?_
            hinvT (some obj) hroot ?_
          · exact hsawT
          · intro _hck
            exact hkcT
          · refine Or.inl ?_
            rw [hpval]
            exact ParserValueDenotes.string obj st cs hcell hcp
        · refine sd_denotes_ok (S := S) (s := s) (t := t)
            (cacheKeys := cacheKeys) (p := p) (cs := cs)
            hpval hpnext.symm ?_ hdocT hnT hrefT hcoT ?_
            hinvT none hroot ?_
          · exact hsawT
          · intro _hck
            exact hkcT
          · refine Or.inr ?_
            exact hph
    | error t e =>
        dsimp only
        rw [hscan] at hscanModel
        unfold ParserScanModel at hscanModel
        have hcs := cs_parserStringScanSource (effects := effects) heff s s.i
          hinv rfl
        rw [hscan] at hcs
        unfold CsScanSpec at hcs
        rcases hcs with ⟨hinvT, hdocT, hnT, hcoT, hiT, hthread, hsawT,
          hkcT⟩
        cases e with
        | noMemory =>
            have href : t.refusal = s.refusal :=
              ParserRefusalThread.error_eq (s := s) (t := t)
                (e := .noMemory) (by decide) hthread
            exact sd_denotes_noMemory (S := S) (s := s) (t := t)
              (cacheKeys := cacheKeys) (e := .noMemory) rfl hiT hdocT hnT
              href hcoT (by intro _hck; exact hkcT) hinvT
        | refused =>
            rcases hscanModel with hno | ⟨_hr, hfindNone, htEq⟩
            · cases hno
            · have hstrBad : ModelFused.stringAt s.doc s.i =
                  .bad ⟨ModelFused.RefusalReason.unexpectedEnd, s.i⟩ := by
                unfold ModelFused.stringAt
                split
                · rfl
                · rename_i hclose
                  rw [hfindNone] at hclose
                  cases hclose
              have href : t.refusal = parserRefusalOfModel s
                  ⟨ModelFused.RefusalReason.unexpectedEnd, s.i⟩ := by
                rw [htEq]
                unfold parserFailSource parserRefusalOfModel
                simp [sinkReasonOfModel, Nat.min_eq_left hinv.cursorBound]
              have htDoc : t.doc = s.doc := by
                rw [htEq]
                rfl
              have htN : t.n = s.n := by
                rw [htEq]
                rfl
              have htI : t.i = s.i := by
                rw [htEq]
                rfl
              have htCo : t.cacheOn = s.cacheOn := by
                rw [htEq]
                rfl
              have htKc : cacheKeys = false → t.keyCache = s.keyCache := by
                intro _hck
                rw [htEq]
                rfl
              rw [hstrBad]
              exact sd_denotes_bad_refused href htDoc htN htI htCo htKc
        | pyError =>
            rcases hscanModel with hno | ⟨hr, _, _⟩
            · cases hno
            · cases hr
        | badTape =>
            rcases hscanModel with hno | ⟨hr, _, _⟩
            · cases hno
            · cases hr
        | other err =>
            rcases hscanModel with hno | ⟨hr, _, _⟩
            · cases hno
            · cases hr
    | done s0 close special high =>
        dsimp only
        rcases parserStringScanSource_done_semantics hinv hscan with
          ⟨hs0, hfacts⟩
        subst s0
        rcases hfacts with ⟨hinvScan, hfind, hspFalse, hhighLow, hspTrue⟩
        cases special with
        | false =>
            have hstart : s.i + 1 ≤ close :=
              ModelFused.findCloseFrom_ge (s.doc.drop (s.i + 1)).toList
                (s.i + 1) close (by simpa [ModelFused.findClose] using hfind)
            have hcloseLt : close < s.n := by
              have hcl := ModelFused.findCloseFrom_close_lt hfind
              have hdocLen := sd_doc_size_eq hinv.docShape
              omega
            have hcloseLe : close ≤ s.n := by omega
            have hbodyLen := parserBodyBytes_length_local (s := s)
              (bodyStart := s.i + 1) (close := close) hinv.docShape hstart
              hcloseLe
            have hascii : high = false → ∀ k, s.i + 1 ≤ k → k < close →
                (parserDocByte s k).toNat < 0x80 := by
              intro hhi k hk1 hk2
              exact hhighLow rfl hhi k hk1 hk2
            exact sd_parseStringPlainSource_denotes (effects := effects) heff
              (s0 := s) (cacheKeys := cacheKeys) (high := high)
              (close := close) (bodyStart := s.i + 1)
              (len := close - (s.i + 1))
              (body := parserBodyBytes s (s.i + 1) close)
              hinv (hspFalse rfl) hfind rfl (by omega) hbodyLen.symm rfl
              hascii hcacheContent hcacheHit
        | true =>
            exact sd_parseEscapedStagedSource_denotes (effects := effects)
              heff (s := s) (q := s.i) (bodyStart := s.i + 1)
              (close := close) (cacheKeys := cacheKeys)
              hinv rfl rfl hfind (hspTrue rfl)
  rw [h] at hden
  exact hden
end Zjson.ParserProof.FusedRefinement
