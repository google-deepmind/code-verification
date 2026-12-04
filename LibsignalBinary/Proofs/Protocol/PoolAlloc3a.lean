/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2 -- proof-setup: allow-public-import

/-!
# Amortized `Chain::clone` Costs & Unified Contract (`Protocol.PoolAlloc3a`)

Part of [LibsignalBinary](../../../README.md).

Defines amortized clone cost functions (`100%` `rfl`-identical to `Cli.RatchetDefs`) and
instantiates `SessionClone1.proto_chain_clone_unified_ok` to `CodecCloneHeap64`
(`amortized_proto_chain_clone_gen_ok`, `amortized_proto_chain_clone_cloneHeap_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc3a

open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk Dfrac GName SepProp SepPersistent Entails ptsToUninit)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoMessageKeyData ProtoChainData
  ProtoChainOwn ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat
  vecU8ClonePhysCost vecU8CloneSlotsCost optChainKeyClonePhysCost optChainKeyCloneSlotsCost
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost
  ProtoChainCloneBounded max_malloc_req_lt_pow63)
open LibsignalBinary.Proofs.Protocol.SessionClone1 (protoChainCloneAtom
  vecU8Cost mkCost mkSliceCost vecMkCost optCkCost chainCost
  protoChainCloneCostSpec proto_chain_clone_unified_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc1 (amortizedAllocPhys amortizedAllocSlots)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2a (amortizedAllocSlots64)
open LibsignalBinary.Proofs.Protocol.PoolAlloc2 (CodecCloneHeap64 codecCloneHeap64_mono
  rdlAllocAmortized64Spec rdl_alloc_std64_of_amortized64
  rust_alloc_amortized64_cloneHeap_in_runtime_ctx)

/-! ## 1. Amortized Clone Cost Definitions (`rfl`-Identical to `Cli.RatchetDefs`) -/

@[expose] def amortizedVecClonePhys (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else if bs.length ≤ 64 then 2048 else mallocPhysCost bs.length

@[expose] def amortizedVecCloneSlots (bs : List (BitVec 8)) : Nat :=
  if bs.length = 0 then 0 else if bs.length ≤ 64 then 1 else mallocSlotsCost bs.length

@[expose] def amortizedMkClonePhys (mk : ProtoMessageKeyData) : Nat :=
  amortizedVecClonePhys mk.cipherKey + amortizedVecClonePhys mk.macKey +
    amortizedVecClonePhys mk.iv + amortizedVecClonePhys mk.seed

@[expose] def amortizedMkCloneSlots (mk : ProtoMessageKeyData) : Nat :=
  amortizedVecCloneSlots mk.cipherKey + amortizedVecCloneSlots mk.macKey +
    amortizedVecCloneSlots mk.iv + amortizedVecCloneSlots mk.seed

@[expose] def amortizedMkSliceClonePhys : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => amortizedMkClonePhys mk + amortizedMkSliceClonePhys mks

@[expose] def amortizedMkSliceCloneSlots : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => amortizedMkCloneSlots mk + amortizedMkSliceCloneSlots mks

@[expose] def amortizedVecMkClonePhys (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocPhysCost (104 * mks.length) + amortizedMkSliceClonePhys mks

@[expose] def amortizedVecMkCloneSlots (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else mallocSlotsCost (104 * mks.length) + amortizedMkSliceCloneSlots mks

@[expose] def amortizedProtoChainClonePhys (ch : ProtoChainData) : Nat :=
  vecU8ClonePhysCost ch.senderRatchetKey + vecU8ClonePhysCost ch.senderRatchetKeyPrivate +
    optChainKeyClonePhysCost ch.chainKey + amortizedVecMkClonePhys ch.messageKeys

@[expose] def amortizedProtoChainCloneSlots (ch : ProtoChainData) : Nat :=
  vecU8CloneSlotsCost ch.senderRatchetKey + vecU8CloneSlotsCost ch.senderRatchetKeyPrivate +
    optChainKeyCloneSlotsCost ch.chainKey + amortizedVecMkCloneSlots ch.messageKeys

@[expose] def amortizedOptChainClonePhys : Option ProtoChainData → Nat
  | none => 0
  | some ch => amortizedProtoChainClonePhys ch

@[expose] def amortizedOptChainCloneSlots : Option ProtoChainData → Nat
  | none => 0
  | some ch => amortizedProtoChainCloneSlots ch

@[expose] def amortizedChainSliceClonePhys : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => amortizedProtoChainClonePhys ch + amortizedChainSliceClonePhys chs

@[expose] def amortizedChainSliceCloneSlots : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => amortizedProtoChainCloneSlots ch + amortizedChainSliceCloneSlots chs

@[expose] def amortizedVecChainClonePhys (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocPhysCost (104 * chs.length) + amortizedChainSliceClonePhys chs

@[expose] def amortizedVecChainCloneSlots (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else mallocSlotsCost (104 * chs.length) + amortizedChainSliceCloneSlots chs

@[expose] def amortizedSessionClonePhysCost (sd : ProtoSessionData) : Nat :=
  vecU8ClonePhysCost sd.localIdentityPublic + vecU8ClonePhysCost sd.remoteIdentityPublic +
  vecU8ClonePhysCost sd.rootKey + amortizedOptChainClonePhys sd.senderChain +
  amortizedVecChainClonePhys sd.receiverChains + optPendingPreKeyClonePhysCost sd.pendingPreKey +
  optPendingKyberClonePhysCost sd.pendingKyberPreKey + vecU8ClonePhysCost sd.aliceBaseKey +
  vecU8ClonePhysCost sd.pqRatchetState

@[expose] def amortizedSessionCloneSlotsCost (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey + amortizedOptChainCloneSlots sd.senderChain +
  amortizedVecChainCloneSlots sd.receiverChains + optPendingPreKeyCloneSlotsCost sd.pendingPreKey +
  optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey +
  vecU8CloneSlotsCost sd.pqRatchetState

@[expose] def amortizedOptSessionClonePhys : Option ProtoSessionData → Nat
  | none => 0
  | some sd => amortizedSessionClonePhysCost sd

@[expose] def amortizedOptSessionCloneSlots : Option ProtoSessionData → Nat
  | none => 0
  | some sd => amortizedSessionCloneSlotsCost sd

/-! ### Exact `1/64`-VMA-Slot Clone Cost Definitions (`4/64 = 1/16` Slot per `≤ 64`-B `Vec<u8>`) -/

@[expose] def amortizedVecCloneSlots64 (bs : List (BitVec 8)) : Nat :=
  amortizedAllocSlots64 bs.length

@[expose] def amortizedMkCloneSlots64 (mk : ProtoMessageKeyData) : Nat :=
  amortizedVecCloneSlots64 mk.cipherKey + amortizedVecCloneSlots64 mk.macKey +
    amortizedVecCloneSlots64 mk.iv + amortizedVecCloneSlots64 mk.seed

@[expose] def amortizedMkSliceCloneSlots64 : List ProtoMessageKeyData → Nat
  | [] => 0
  | mk :: mks => amortizedMkCloneSlots64 mk + amortizedMkSliceCloneSlots64 mks

@[expose] def amortizedVecMkCloneSlots64 (mks : List ProtoMessageKeyData) : Nat :=
  if mks.length = 0 then 0 else 64 * mallocSlotsCost (104 * mks.length) + amortizedMkSliceCloneSlots64 mks

@[expose] def amortizedProtoChainCloneSlots64 (ch : ProtoChainData) : Nat :=
  64 * vecU8CloneSlotsCost ch.senderRatchetKey + 64 * vecU8CloneSlotsCost ch.senderRatchetKeyPrivate +
    64 * optChainKeyCloneSlotsCost ch.chainKey + amortizedVecMkCloneSlots64 ch.messageKeys

@[expose] def amortizedOptChainCloneSlots64 : Option ProtoChainData → Nat
  | none => 0
  | some ch => amortizedProtoChainCloneSlots64 ch

@[expose] def amortizedChainSliceCloneSlots64 : List ProtoChainData → Nat
  | [] => 0
  | ch :: chs => amortizedProtoChainCloneSlots64 ch + amortizedChainSliceCloneSlots64 chs

@[expose] def amortizedVecChainCloneSlots64 (chs : List ProtoChainData) : Nat :=
  if chs.length = 0 then 0 else 64 * mallocSlotsCost (104 * chs.length) + amortizedChainSliceCloneSlots64 chs

@[expose] def amortizedSessionCloneSlotsCost64 (sd : ProtoSessionData) : Nat :=
  vecU8CloneSlotsCost sd.localIdentityPublic + vecU8CloneSlotsCost sd.remoteIdentityPublic +
  vecU8CloneSlotsCost sd.rootKey +
  (amortizedOptChainCloneSlots64 sd.senderChain + amortizedVecChainCloneSlots64 sd.receiverChains + 63) / 64 +
  optPendingPreKeyCloneSlotsCost sd.pendingPreKey +
  optPendingKyberCloneSlotsCost sd.pendingKyberPreKey + vecU8CloneSlotsCost sd.aliceBaseKey +
  vecU8CloneSlotsCost sd.pqRatchetState

@[expose] def amortizedOptSessionCloneSlots64 : Option ProtoSessionData → Nat
  | none => 0
  | some sd => amortizedSessionCloneSlotsCost64 sd

@[expose] def amortizedProtoChainCloneSpec (heap64 : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail64 allocStackNeed : Nat) : AbiSpec where
  stackNeed := 208 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ sretPtr.toNat + 104 ≤ 2 ^ 64 ∧
      ProtoChainCloneBounded ch ∧ amortizedProtoChainClonePhys ch ≤ physAvail ∧
      amortizedProtoChainCloneSlots64 ch ≤ slotsAvail64⌝ ∗
    ptsToUninit sretPtr 104 ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗ heap64 physAvail slotsAvail64
  post := fun _ _ =>
    ProtoChainOwn dstBlock sretPtr .full ch ∗ ProtoChainOwn srcBlock srcPtr dq ch ∗
    heap64 (physAvail - amortizedProtoChainClonePhys ch)
      (slotsAvail64 - amortizedProtoChainCloneSlots64 ch)

@[simp] theorem amortizedProtoChainCloneSpec_frameX16 (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (pa sa sn : Nat) :
    (amortizedProtoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem amortizedProtoChainCloneSpec_frameX30 (heap : Nat → Nat → SepProp)
    (dstBlock srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64) (dq : Dfrac)
    (ch : ProtoChainData) (pa sa sn : Nat) :
    (amortizedProtoChainCloneSpec heap dstBlock srcBlock sretPtr srcPtr dq ch pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Amortized `Chain::clone` Instantiations via `SessionClone1.proto_chain_clone_unified_ok` -/

private theorem vecU8Cost_amortizedPhys (bs : List (BitVec 8)) :
    vecU8Cost amortizedAllocPhys bs = amortizedVecClonePhys bs := by
  by_cases h0 : bs.length = 0 <;> simp [vecU8Cost, amortizedVecClonePhys, amortizedAllocPhys, h0]

private theorem vecU8Cost_amortizedSlots64 (bs : List (BitVec 8)) :
    vecU8Cost amortizedAllocSlots64 bs = amortizedVecCloneSlots64 bs := by
  by_cases h0 : bs.length = 0 <;> simp [vecU8Cost, amortizedVecCloneSlots64, amortizedAllocSlots64, h0]

private theorem vecU8Cost_std64 (bs : List (BitVec 8)) :
    vecU8Cost (fun n => 64 * mallocSlotsCost n) bs = 64 * vecU8CloneSlotsCost bs := by
  by_cases h0 : bs.length = 0 <;> simp [vecU8Cost, vecU8CloneSlotsCost, h0]

private theorem mkSliceCost_amortizedPhys : ∀ mks,
    mkSliceCost amortizedAllocPhys mks = amortizedMkSliceClonePhys mks
  | [] => rfl
  | mk :: mks => by
    simp only [mkSliceCost, amortizedMkSliceClonePhys, mkCost, amortizedMkClonePhys,
      vecU8Cost_amortizedPhys, mkSliceCost_amortizedPhys mks]

private theorem mkSliceCost_amortizedSlots64 : ∀ mks,
    mkSliceCost amortizedAllocSlots64 mks = amortizedMkSliceCloneSlots64 mks
  | [] => rfl
  | mk :: mks => by
    simp only [mkSliceCost, amortizedMkSliceCloneSlots64, mkCost, amortizedMkCloneSlots64,
      vecU8Cost_amortizedSlots64, mkSliceCost_amortizedSlots64 mks]

private theorem chainCost_amortizedPhys (ch : ProtoChainData) :
    chainCost mallocPhysCost amortizedAllocPhys ch = amortizedProtoChainClonePhys ch := by
  dsimp only [chainCost, amortizedProtoChainClonePhys, vecMkCost, amortizedVecMkClonePhys,
    optCkCost, optChainKeyClonePhysCost]
  cases ch.chainKey <;> simp [vecU8Cost, vecU8ClonePhysCost, mkSliceCost_amortizedPhys]

private theorem chainCost_amortizedSlots64 (ch : ProtoChainData) :
    chainCost (fun n => 64 * mallocSlotsCost n) amortizedAllocSlots64 ch =
      amortizedProtoChainCloneSlots64 ch := by
  dsimp only [chainCost, amortizedProtoChainCloneSlots64, vecMkCost, amortizedVecMkCloneSlots64,
    optCkCost, optChainKeyCloneSlotsCost]
  cases ch.chainKey <;> simp [vecU8Cost_std64, mkSliceCost_amortizedSlots64]

theorem amortized_proto_chain_clone_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block srcBlock : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat) (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hmono : ∀ {pa' pa0 sa' sa0 : Nat}, pa' ≤ pa0 → sa' ≤ sa0 → heap pa0 sa0 ⊢ heap pa' sa')
    (halloc_am : ∀ pa sa,
      AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
        (rdlAllocAmortized64Spec heap block pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
      (amortizedProtoChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail allocStackNeed) := by
  have h := proto_chain_clone_unified_ok heap block srcBlock allocStackNeed
    mallocPhysCost (fun n => 64 * mallocSlotsCost n) amortizedAllocPhys amortizedAllocSlots64
    sretPtr srcPtr dq ch physAvail slotsAvail hpl hctx hrt
    (fun pa sa => rdl_alloc_std64_of_amortized64 hmono (halloc_am pa sa))
    halloc_am
  have heq : protoChainCloneCostSpec heap block srcBlock
      (chainCost mallocPhysCost amortizedAllocPhys)
      (chainCost (fun n => 64 * mallocSlotsCost n) amortizedAllocSlots64)
      sretPtr srcPtr dq ch physAvail slotsAvail allocStackNeed =
      amortizedProtoChainCloneSpec heap block srcBlock sretPtr srcPtr dq ch
        physAvail slotsAvail allocStackNeed := by
    dsimp only [protoChainCloneCostSpec, amortizedProtoChainCloneSpec]
    rw [chainCost_amortizedPhys, chainCost_amortizedSlots64]
  exact heq ▸ h

theorem amortized_proto_chain_clone_cloneHeap_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (paFloor saFloor : Nat) (srcBlock : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (remPhys remSlots64 : Nat)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr protoChainCloneAtom.id) ctx
      (amortizedProtoChainCloneSpec (CodecCloneHeap64 γ pl paFloor saFloor) (MallocngBlock γ)
        srcBlock sretPtr srcPtr dq ch remPhys remSlots64 4880) :=
  amortized_proto_chain_clone_gen_ok (CodecCloneHeap64 γ pl paFloor saFloor) (MallocngBlock γ)
    srcBlock 4880 sretPtr srcPtr dq ch remPhys remSlots64 hpl hctx hrt
    (fun hp hs => codecCloneHeap64_mono γ pl (Nat.le_refl _) (Nat.le_refl _) hp hs)
    (rust_alloc_amortized64_cloneHeap_in_runtime_ctx hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hpl.runtime hrt hm paFloor saFloor)

end LibsignalBinary.Proofs.Protocol.PoolAlloc3a
