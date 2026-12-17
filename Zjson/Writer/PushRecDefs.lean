import Zjson.Semantics.Model.Store
import Zjson.Semantics.Model.StoreFacts
import Zjson.JsonSurface.Writer.Contract
import Zjson.JsonSurface.DenoteExt.Machine

namespace Zjson.Writer

open Zjson.Core
open Zjson.Semantics.Model
open Zjson.JsonSurface.Writer (packedWord room)
open Zjson.JsonSurface.DenoteExt (EEnv EValue)

/-- The count cell's byte range is outside the whole prefix range. -/
def PrefixDisjoint (rec cnt : PtrDesc) (k : Nat) : Prop :=
  rec.alloc ≠ cnt.alloc ∨ cnt.offset + cnt.elem.bytes ≤ rec.offset ∨
    rec.offset + k * rec.elem.bytes ≤ cnt.offset

/-- The tape's initialised prefix spells the word list `ws`. -/
def TapePrefix (h : Heap) (p : PtrDesc) (ws : List Nat) : Prop :=
  ∀ i, i < ws.length → Ptr.read? p h i = .ok (ws.getD i 0)

/-- A store disjoint from every element of a tape prefix preserves the prefix
reads. -/
theorem tapePrefix_storeBytes_disjoint {h : Heap} {p q : PtrDesc}
    {i v : Nat} {ws : List Nat}
    (hp : TapePrefix h p ws)
    (hdisj : ∀ j, j < ws.length → ElemDisjoint q i p j) :
    TapePrefix (storeBytes h q i v) p ws := by
  intro j hj
  rw [Ptr.read?_storeBytes_disjoint h q p i j v (hdisj j hj)]
  exact hp j hj

/-- The five parameter bindings of the pinned writer. -/
def pushRecEnv (rec cnt : PtrDesc) (tag start stop : Nat) : EEnv :=
  [⟨0, .ptr rec, .const⟩, ⟨1, .ptr cnt, .const⟩,
   ⟨2, .scalar (.u64 (UInt64.ofNat tag)), .const⟩,
   ⟨3, .scalar (.u64 (UInt64.ofNat start)), .const⟩,
   ⟨4, .scalar (.u64 (UInt64.ofNat stop)), .const⟩]

/-- The writer's precondition, over the bound parameter environment and heap.
It contains only the writer's own obligations; the caller's span ordering and
input-length bounds are deliberately absent. -/
structure PushRecPre (env : EEnv) (h : Heap) (rec cnt : PtrDesc)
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
  roomBound : room k capacity
  tapeExtent : ∃ a, h.lookup rec.alloc = some a ∧
    rec.offset + capacity * rec.elem.bytes ≤ a.extent
  «prefix» : TapePrefix h rec ws
  prefixLen : ws.length = k
  slotDisjointCount : ElemDisjoint rec k cnt 0
  prefixDisjointCount : PrefixDisjoint rec cnt k
  castDefined : k < 2 ^ 64
  incrementDefined : k + 1 ≤ Ty.maxValue .u64
  tagFits : tag < 2 ^ 4
  startFits : start < 2 ^ 30
  stopFits : stop < 2 ^ 30

/-- The writer's postcondition: the count advanced, the prefix now ends in the
packed record, and every byte and initialisation bit outside the written slot
and count cell is unchanged. -/
structure PushRecPost (h h' : Heap) (rec cnt : PtrDesc)
    (tag start stop k : Nat) (ws : List Nat) : Prop where
  countAdvanced : Ptr.read? cnt h' 0 = .ok (k + 1)
  prefixRecords : TapePrefix h' rec (ws ++ [packedWord tag start stop])
  frame : HeapFrame h h'
    (fun id off => InElem rec k id off ∨ InElem cnt 0 id off)

end Zjson.Writer

#print axioms Zjson.Writer.tapePrefix_storeBytes_disjoint
