/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.TripleRatchet.LibsignalTripleRatchetProst -- proof-setup: allow-public-import

/-!
# External `Wire` & `Spqr` Callee `AbiSpec` Interfaces (`Protocol.DefsSpecsWire`)

Parameterized external callee contracts (`MaxLogOffCtx`, `ProtocolExtWire`, `ProtocolExtSpqr`)
for `GeneratedLean.ProtocolAtoms` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DefsSpecsWire

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit sepExists
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open CryptoVerification.LibsignalTripleRatchet (varintSlow)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open LibsignalBinary.Proofs.Protocol.Placement (
  maxLogLevelFilterSym
  uuidTryParseSym decodeErrorFromKindSym decodeErrorPushSym bytesFromVecSym
  decodeVarintSlowSym spqrInitialStateSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own ProstStackEntry ProstDecodeErrorInnerOwn
)

/-! ## 1. Persistent `MAX_LOG_LEVEL_FILTER == 0` Invariant -/

@[expose] def MaxLogOffCtx (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64

instance instSepPersistentMaxLogOffCtx (pl : LinkPlacement) :
    SepPersistent (MaxLogOffCtx pl) := by
  unfold MaxLogOffCtx
  infer_instance

/-! ## 2. `Wire` Callee Contracts (`Uuid`, `prost::error::DecodeError`, `bytes::Bytes`) -/

@[expose] def UuidTryParseOutOwn (sretPtr : BitVec 64)
    (res : Option (List.Vector (BitVec 8) 16)) : SepProp :=
  match res with
  | some uuid =>
    ptsTo sretPtr .full (leBytes32 0xffffffff#32 ++ uuid.toList)
  | none =>
    ∃ₛ tag : BitVec 32,
      ⌜tag ≠ 0xffffffff#32⌝ ∗
      ptsTo sretPtr .full (leBytes32 tag) ∗
      ptsToUninit (sretPtr + 4#64) 16

@[expose] def uuidTryParseCallSpec (stackNeed : Nat)
    (strPtr sretPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 str.length ∧ rb.x8 = sretPtr ∧
      str.length < 2 ^ 64 ∧ strPtr.toNat + str.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 4 = 0 ∧ sretPtr.toNat + 20 ≤ 2 ^ 64⌝ ∗
    ptsTo strPtr dq str ∗
    ptsToUninit sretPtr 20
  post := fun _ _ =>
    ptsTo strPtr dq str ∗
    UuidTryParseOutOwn sretPtr (uuidTryParse str)

theorem uuidTryParseCallSpec_frameX16 (stackNeed : Nat)
    (strPtr sretPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) :
    (uuidTryParseCallSpec stackNeed strPtr sretPtr dq str).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem uuidTryParseCallSpec_frameX30 (stackNeed : Nat)
    (strPtr sretPtr : BitVec 64) (dq : Dfrac) (str : List (BitVec 8)) :
    (uuidTryParseCallSpec stackNeed strPtr sretPtr dq str).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def prostRawVecGrowOneCap (oldCap : Nat) : Nat :=
  Nat.max 4 (2 * oldCap)

@[expose] def prostGrowPhysAfter (oldCap newCap physAvail : Nat) : Nat :=
  if 0 < oldCap then
    physAvail - reallocPhysCost (32 * newCap) + freePhysRefund (32 * oldCap)
  else
    physAvail - mallocPhysCost (32 * newCap)

@[expose] def prostGrowSlotsAfter (oldCap newCap slotsAvail : Nat) : Nat :=
  if 0 < oldCap then
    slotsAvail - reallocSlotsCost (32 * newCap)
  else
    slotsAvail - mallocSlotsCost (32 * newCap)

@[expose] def ProstGrowBudgetOk (oldCap newCap physAvail slotsAvail : Nat) : Prop :=
  if 0 < oldCap then
    reallocPhysCost (32 * newCap) ≤ physAvail ∧ reallocSlotsCost (32 * newCap) ≤ slotsAvail
  else
    mallocPhysCost (32 * newCap) ≤ physAvail ∧ mallocSlotsCost (32 * newCap) ≤ slotsAvail

@[expose] def prostPushCapAfter (cap len : Nat) : Nat :=
  if len < cap then cap else prostRawVecGrowOneCap cap

@[expose] def prostPushPhysAfter (cap len physAvail : Nat) : Nat :=
  if len < cap then physAvail else prostGrowPhysAfter cap (prostRawVecGrowOneCap cap) physAvail

@[expose] def prostPushSlotsAfter (cap len slotsAvail : Nat) : Nat :=
  if len < cap then slotsAvail else prostGrowSlotsAfter cap (prostRawVecGrowOneCap cap) slotsAvail

@[expose] def ProstPushBudgetOk (cap len physAvail slotsAvail : Nat) : Prop :=
  if len < cap then True
  else
    32 * prostRawVecGrowOneCap cap ≤ MAX_MALLOC_REQ ∧
    ProstGrowBudgetOk cap (prostRawVecGrowOneCap cap) physAvail slotsAvail

@[expose] def prostDecodeErrorFromCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
      mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ptsTo kindPtr dq kindBytes ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsTo kindPtr dq kindBytes ∗
    ProstDecodeErrorInnerOwn block rb'.x0 kindBytes 0 [] ∗
    heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

theorem prostDecodeErrorFromCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) :
    (prostDecodeErrorFromCallSpec heap block kindPtr dq kindBytes physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostDecodeErrorFromCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (physAvail slotsAvail stackNeed : Nat) :
    (prostDecodeErrorFromCallSpec heap block kindPtr dq kindBytes physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def prostDecodeErrorPushCallSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧
      ProstPushBudgetOk cap es.length physAvail slotsAvail⌝ ∗
    ptsToU64 selfPtr dq boxPtr ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToU64 selfPtr dq boxPtr ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes
      (prostPushCapAfter cap es.length) (es ++ [entry]) ∗
    heap (prostPushPhysAfter cap es.length physAvail)
      (prostPushSlotsAfter cap es.length slotsAvail)

theorem prostDecodeErrorPushCallSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail stackNeed : Nat) :
    (prostDecodeErrorPushCallSpec heap block selfPtr dq boxPtr kindBytes cap es entry
      physAvail slotsAvail stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostDecodeErrorPushCallSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail stackNeed : Nat) :
    (prostDecodeErrorPushCallSpec heap block selfPtr dq boxPtr kindBytes cap es entry
      physAvail slotsAvail stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def VecU8HeaderOwn (addr : BitVec 64) (dq : Dfrac) (cap ptr len : BitVec 64) : SepProp :=
  ptsToU64 addr dq cap ∗ ptsToU64 (addr + 8#64) dq ptr ∗ ptsToU64 (addr + 16#64) dq len

@[expose] def BytesValOwn (addr vtable ptr len data : BitVec 64) : SepProp :=
  ptsToU64 addr .full vtable ∗ ptsToU64 (addr + 8#64) .full ptr ∗
  ptsToU64 (addr + 16#64) .full len ∗ ptsToU64 (addr + 24#64) .full data

@[expose] def bytesFromVecEmptyCallSpec (emptyVtable : BitVec 64) (stackNeed : Nat)
    (vecPtr bufPtr sretPtr : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    VecU8HeaderOwn vecPtr dq 0#64 bufPtr 0#64 ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    VecU8HeaderOwn vecPtr dq 0#64 bufPtr 0#64 ∗ BytesValOwn sretPtr emptyVtable 1#64 0#64 0#64

theorem bytesFromVecEmptyCallSpec_frameX16 (emptyVtable : BitVec 64) (stackNeed : Nat)
    (vecPtr bufPtr sretPtr : BitVec 64) (dq : Dfrac) :
    (bytesFromVecEmptyCallSpec emptyVtable stackNeed vecPtr bufPtr sretPtr dq).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem bytesFromVecEmptyCallSpec_frameX30 (emptyVtable : BitVec 64) (stackNeed : Nat)
    (vecPtr bufPtr sretPtr : BitVec 64) (dq : Dfrac) :
    (bytesFromVecEmptyCallSpec emptyVtable stackNeed vecPtr bufPtr sretPtr dq).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def bytesFromVecEvenCallSpec (evenVtable : BitVec 64) (stackNeed : Nat)
    (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ rb.x8 = sretPtr ∧ len ≠ 0#64 ∧ bufPtr.getLsbD 0 = false ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    VecU8HeaderOwn vecPtr dq len bufPtr len ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    VecU8HeaderOwn vecPtr dq len bufPtr len ∗
    BytesValOwn sretPtr evenVtable bufPtr len (bufPtr ||| 1#64)

theorem bytesFromVecEvenCallSpec_frameX16 (evenVtable : BitVec 64) (stackNeed : Nat)
    (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac) :
    (bytesFromVecEvenCallSpec evenVtable stackNeed vecPtr bufPtr sretPtr len dq).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem bytesFromVecEvenCallSpec_frameX30 (evenVtable : BitVec 64) (stackNeed : Nat)
    (vecPtr bufPtr sretPtr len : BitVec 64) (dq : Dfrac) :
    (bytesFromVecEvenCallSpec evenVtable stackNeed vecPtr bufPtr sretPtr len dq).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def emptyBytesDropCallSpec (stackNeed : Nat)
    (dataVal slicePtr len : BitVec 64) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = dataVal ∧ rb.x1 = slicePtr ∧ rb.x2 = len⌝
  post := fun _ _ => emp

theorem emptyBytesDropCallSpec_frameX16 (stackNeed : Nat) (dataVal slicePtr len : BitVec 64) :
    (emptyBytesDropCallSpec stackNeed dataVal slicePtr len).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem emptyBytesDropCallSpec_frameX30 (stackNeed : Nat) (dataVal slicePtr len : BitVec 64) :
    (emptyBytesDropCallSpec stackNeed dataVal slicePtr len).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[expose] def promotableEvenDropInlineCallSpec
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (dataVal slicePtr : BitVec 64)
    (off len physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let origPtr := dataVal &&& 0xfffffffffffffffe#64
    let cap := off + len
    ⌜rb.x0 = dataVal ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 len ∧
      dataVal.getLsbD 0 = true ∧ origPtr ≠ 0#64 ∧
      slicePtr = origPtr + BitVec.ofNat 64 off ∧
      1 ≤ cap ∧ cap < 2 ^ 63 ∧ origPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit origPtr cap ∗ block origPtr cap ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    heap (physAvail + freePhysRefund (off + len)) slotsAvail

theorem promotableEvenDropInlineCallSpec_frameX16
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (dataVal slicePtr : BitVec 64) (off len physAvail slotsAvail : Nat) :
    (promotableEvenDropInlineCallSpec heap block stackNeed dataVal slicePtr off len
      physAvail slotsAvail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem promotableEvenDropInlineCallSpec_frameX30
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (dataVal slicePtr : BitVec 64) (off len physAvail slotsAvail : Nat) :
    (promotableEvenDropInlineCallSpec heap block stackNeed dataVal slicePtr off len
      physAvail slotsAvail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

structure ProtocolExtWire (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  uuid_try_parse_ok : ∀ strPtr sretPtr dq str,
    AbiCallOk onExit (pl.symAddr uuidTryParseSym) ctx
      (uuidTryParseCallSpec 1024 strPtr sretPtr dq str)
  prost_err_from_ok : ∀ kindPtr dq kindBytes physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx
      (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr dq kindBytes
        physAvail slotsAvail (32 + m.mallocStackNeed))
  prost_err_push_ok : ∀ selfPtr dq boxPtr kindBytes cap es entry physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (prostDecodeErrorPushCallSpec m.Heap m.Block selfPtr dq boxPtr kindBytes cap es entry
        physAvail slotsAvail (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))
  bytes_empty_and_even :
    ∃ emptyVtable emptyDropFn evenVtable evenDropFn : BitVec 64,
      (ctx ⊢ ptsToU64 (emptyVtable + 32#64) .discarded emptyDropFn) ∧
      (ctx ⊢ ptsToU64 (evenVtable + 32#64) .discarded evenDropFn) ∧
      (∀ vecPtr bufPtr sretPtr dq,
        AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
          (bytesFromVecEmptyCallSpec emptyVtable 48 vecPtr bufPtr sretPtr dq)) ∧
      (∀ vecPtr bufPtr sretPtr len dq,
        AbiCallOk onExit (pl.symAddr bytesFromVecSym) ctx
          (bytesFromVecEvenCallSpec evenVtable 48 vecPtr bufPtr sretPtr len dq)) ∧
      (∀ dataVal slicePtr len,
        AbiCallOk onExit emptyDropFn ctx
          (emptyBytesDropCallSpec 48 dataVal slicePtr len)) ∧
      (∀ dataVal slicePtr off len physAvail slotsAvail,
        AbiCallOk onExit evenDropFn ctx
          (promotableEvenDropInlineCallSpec m.Heap m.Block (48 + m.freeStackNeed)
            dataVal slicePtr off len physAvail slotsAvail))

/-! ## 3. `Spqr` Callee Contracts (`decode_varint_slow`, `spqr::initial_state`) -/

@[expose] def SliceRefOwn (sliceCellPtr dataPtr : BitVec 64) (len : Nat) : SepProp :=
  ptsToU64 sliceCellPtr .full dataPtr ∗
  ptsToU64 (sliceCellPtr + 8#64) .full (BitVec.ofNat 64 len)

@[expose] def invalidVarintKindWord : BitVec 64 := speTagBaseWord + 1#64

@[expose] def DecodeVarintSlowPost (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp)
    (rb' : MachineRegs) : SepProp :=
  match varintSlow bs with
  | some (val, k) =>
    ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr (dataPtr + BitVec.ofNat 64 k) (bs.length - k) ∗
    ptsTo dataPtr dqData bs ∗ errPre
  | none =>
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr
      (dataPtr + BitVec.ofNat 64 (min 10 bs.length))
      (bs.length - min 10 bs.length) ∗
    ptsTo dataPtr dqData bs ∗
    sepExists fun padBs : List (BitVec 8) =>
      ⌜rb'.x0 = 1#64 ∧ padBs.length = 40⌝ ∗
      errPost (leBytes64 invalidVarintKindWord ++ padBs) rb'.x1

@[expose] def decodeVarintSlowCallSpec (stackNeed : Nat)
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outerPtr ∧ bs.length < 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 outerPtr dqOuter sliceCellPtr ∗
    SliceRefOwn sliceCellPtr dataPtr bs.length ∗
    ptsTo dataPtr dqData bs ∗ errPre
  post := fun _ rb' =>
    DecodeVarintSlowPost outerPtr sliceCellPtr dataPtr dqOuter dqData bs errPre errPost rb'

theorem decodeVarintSlowCallSpec_frameX16 (stackNeed : Nat)
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp) :
    (decodeVarintSlowCallSpec stackNeed outerPtr sliceCellPtr dataPtr dqOuter dqData bs
      errPre errPost).FrameX16 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases varintSlow bs <;> rfl

theorem decodeVarintSlowCallSpec_frameX30 (stackNeed : Nat)
    (outerPtr sliceCellPtr dataPtr : BitVec 64)
    (dqOuter dqData : Dfrac) (bs : List (BitVec 8))
    (errPre : SepProp) (errPost : List (BitVec 8) → BitVec 64 → SepProp) :
    (decodeVarintSlowCallSpec stackNeed outerPtr sliceCellPtr dataPtr dqOuter dqData bs
      errPre errPost).FrameX30 := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => ?_⟩
  cases varintSlow bs <;> rfl

/-- `40`-byte `spqr::Params<'a>` (`Spqr/Defs.lean:675`, `rfl`-compatible on field words). -/
@[expose] def SpqrRawParamsOwn (ptr authKeyPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (authKey : List (BitVec 8))
    (maxJump maxOooKeys dir ver minVer : BitVec 32) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
      authKeyPtr ≠ 0#64 ∧ authKey.length < 2 ^ 63 ∧
      authKeyPtr.toNat + authKey.length ≤ 2 ^ 64⌝ ∗
    ptsToU64 ptr dqParams authKeyPtr ∗
    ptsToU64 (ptr + 8#64) dqParams (BitVec.ofNat 64 authKey.length) ∗
    ptsToU32 (ptr + 0x10#64) dqParams maxJump ∗
    ptsToU32 (ptr + 0x14#64) dqParams maxOooKeys ∗
    ptsToU32 (ptr + 0x18#64) dqParams dir ∗
    ptsToU32 (ptr + 0x1c#64) dqParams ver ∗
    ptsToU32 (ptr + 0x20#64) dqParams minVer ∗
    ptsTo (ptr + 0x24#64) dqParams pad ∗
    ptsTo authKeyPtr dqKey authKey

/-- `spqr::initial_state` on Bob's V1 session parameters (`maxOooKeys = 2000`, `dir = 1` (`B2A`),
`ver = 1`, `minVer = 1`, `authKey.length = 32`, `maxJump = if unauth then 0xffffffff else 25000`),
returning `Ok(spqrInitB2A unauth authKey)`. -/
@[expose] def spqrInitialStateB2ACallSpec
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed physBudget slotsBudget : Nat)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ⌜rb.x0 = paramsPtr ∧ rb.x8 = sretPtr ∧ authKey.length = 32 ∧
      paramsPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      physBudget ≤ physAvail ∧ slotsBudget ≤ slotsAvail⌝ ∗
    SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
      maxJump 2000#32 1#32 1#32 1#32 ∗
    ptsToUninit sretPtr 32 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let maxJump : BitVec 32 := if unauth then 0xffffffff#32 else 25000#32
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physBudget ≤ physAfter ∧ slotsAvail - slotsBudget ≤ slotsAfter⌝ ∗
      SpqrRawParamsOwn paramsPtr authKeyPtr dqParams dqKey authKey
        maxJump 2000#32 1#32 1#32 1#32 ∗
      ptsToU64 sretPtr .full 0#64 ∗
      RustVecU8Own block (sretPtr + 8#64) .full (spqrInitB2A unauth authKey) ∗
      heap physAfter slotsAfter

theorem spqrInitialStateB2ACallSpec_frameX16
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed physBudget slotsBudget : Nat)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    (spqrInitialStateB2ACallSpec spqrInitB2A heap block stackNeed physBudget slotsBudget
      paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqrInitialStateB2ACallSpec_frameX30
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed physBudget slotsBudget : Nat)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac)
    (unauth : Bool) (authKey : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    (spqrInitialStateB2ACallSpec spqrInitB2A heap block stackNeed physBudget slotsBudget
      paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

structure ProtocolExtSpqr (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)) : Prop where
  decode_varint_slow_ok : ∀ outerPtr sliceCellPtr dataPtr dqOuter dqData bs physAvail slotsAvail,
    AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail)
        (fun kindBs boxPtr =>
          ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)))
  spqr_initial_state_b2a_ok :
    ∀ paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail,
      AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
        (spqrInitialStateB2ACallSpec spqrInitB2A m.Heap m.Block
          (65536 + Nat.max m.mallocStackNeed m.reallocStackNeed) 1572864 384
          paramsPtr authKeyPtr sretPtr dqParams dqKey unauth authKey physAvail slotsAvail)

end LibsignalBinary.Proofs.Protocol.DefsSpecsWire
