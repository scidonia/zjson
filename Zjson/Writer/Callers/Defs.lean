import Zjson.Writer.PushRecProof
import Zjson.JsonSurface.DenoteExt.Core
import Zjson.JsonSurface.Writer.Contract

namespace Zjson.Writer.Callers

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface.Writer (room)
open Zjson.JsonSurface.DenoteExt (EEnv EValue)

/-! ## The pinned tape kinds

`kernel/json/zig/walk.zig:71-81` numbers the record kinds; these are the four
the object caller shapes write. -/

/-- The open-object kind `valueAtToken` writes at `walk.zig:453`. -/
def TAG_OPEN_OBJECT : Nat := 2

/-- The close-object kind `objectLoop` writes at `walk.zig:511` and `walk.zig:553`. -/
def TAG_CLOSE_OBJECT : Nat := 3

/-- The comma kind `objectLoop` writes at `walk.zig:559`. -/
def TAG_COMMA : Nat := 4

/-- The colon kind `objectLoop` writes at `walk.zig:538`. -/
def TAG_COLON : Nat := 5

/-- The pointer, count, prefix, and parameter state both pinned call sites
share with the writer contract: every `PushRecPre` field except the caller's
room test and the three field-fit bounds, which each caller derives from its
own span and input invariants. -/
structure CallerState (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
    (tag start stop k capacity : Nat) (ws : List Nat) : Prop where
  recVal : EEnv.lookup env 0 = some ⟨0, .ptr rec, .const⟩
  cntVal : EEnv.lookup env 1 = some ⟨1, .ptr cnt, .const⟩
  tagVal : EEnv.lookup env 2 = some ⟨2, .scalar (.u64 (UInt64.ofNat tag)), .const⟩
  startVal : EEnv.lookup env 3 = some ⟨3, .scalar (.u64 (UInt64.ofNat start)), .const⟩
  stopVal : EEnv.lookup env 4 = some ⟨4, .scalar (.u64 (UInt64.ofNat stop)), .const⟩
  recElem : rec.elem = .u64
  recMany : rec.many = true
  recWritable : rec.isConst = false
  cntElem : cnt.elem = .u64
  cntSingle : cnt.many = false
  cntWritable : cnt.isConst = false
  recAligned : rec.offset % 8 = 0
  cntAligned : cnt.offset % 8 = 0
  countValue : Ptr.read? cnt h 0 = .ok k
  countWritable : Ptr.writeFault? cnt h 0 = none
  tapeExtent : ∃ a, h.lookup rec.alloc = some a ∧
    rec.offset + capacity * rec.elem.bytes ≤ a.extent
  «prefix» : TapePrefix h rec ws
  prefixLen : ws.length = k
  slotDisjointCount : ElemDisjoint rec k cnt 0
  prefixDisjointCount : PrefixDisjoint rec cnt k
  castDefined : k < 2 ^ 64
  incrementDefined : k + 1 ≤ Ty.maxValue .u64

/-- A caller state plus the caller's room test and the three field-fit bounds
establishes the writer's precondition. -/
theorem callerState_pre {env : EEnv} {h : Heap} {rec cnt : PtrDesc}
    {tag start stop k capacity : Nat} {ws : List Nat}
    (hs : CallerState env h rec cnt tag start stop k capacity ws)
    (hroom : room k capacity) (htag : tag < 2 ^ 4)
    (hstart : start < 2 ^ 30) (hstop : stop < 2 ^ 30) :
    PushRecPre env h rec cnt tag start stop k capacity ws :=
  { recVal := hs.recVal
    cntVal := hs.cntVal
    tagVal := hs.tagVal
    startVal := hs.startVal
    stopVal := hs.stopVal
    recElem := hs.recElem
    recMany := hs.recMany
    recWritable := hs.recWritable
    cntElem := hs.cntElem
    cntSingle := hs.cntSingle
    cntWritable := hs.cntWritable
    recAligned := hs.recAligned
    cntAligned := hs.cntAligned
    countValue := hs.countValue
    countWritable := hs.countWritable
    roomBound := hroom
    tapeExtent := hs.tapeExtent
    «prefix» := hs.«prefix»
    prefixLen := hs.prefixLen
    slotDisjointCount := hs.slotDisjointCount
    prefixDisjointCount := hs.prefixDisjointCount
    castDefined := hs.castDefined
    incrementDefined := hs.incrementDefined
    tagFits := htag
    startFits := hstart
    stopFits := hstop }

end Zjson.Writer.Callers
